/* cast_wide.h : CAST風 64バイト幅ブロック暗号 (Feistel, 16ラウンド)
 *
 * CAST-128 の骨格をそのまま幅広にしたもの:
 *   - Feistel 構造           (L,R) -> (R, L ^ F(R))
 *   - ラウンドごとの Km(加算/XOR/減算の相手) と Kr(回転量)
 *   - 8bit->32bit の S-box 4個を、バイトに分解した入力で引く
 *   - F のタイプ1/2/3 (+ ^ - の混ぜ順) をラウンドごとに巡回
 * CAST-128 との違い:
 *   - ブロック幅 64バイト (半分 8語 x 32bit)。F は R の全8語を隣の語と混ぜてから
 *     語ごとに CAST の F を適用する (語をまたいだ拡散のため)。
 *   - S-box / Km / Kr は固定表ではなく、32バイト鍵から ChaCha20 で生成する鍵依存表。
 *     (本物の CAST の S-box は bent 関数から作った設計表。ここはランダム表なので
 *      差分・線形特性の保証は無い。)
 *
 * 注意: 独自構成であり第三者の解析を受けていない。S-box 参照は鍵依存インデックスの
 * テーブル引きなのでキャッシュタイミング攻撃にも弱い。
 */
#ifndef CAST_WIDE_H
#define CAST_WIDE_H

#include <stdint.h>
#include <string.h>

#define CW_BLOCK  64
#define CW_ROUNDS 16
#define CW_HALFW  8              /* 半ブロックの語数 (8 x 4 = 32バイト) */

typedef struct {
    uint32_t S[4][256];
    uint32_t Km[CW_ROUNDS];
    uint8_t  Kr[CW_ROUNDS];
} cw_ctx;

static inline uint32_t cw_rotl(uint32_t x, unsigned n)
{
    n &= 31;
    return n ? (x << n) | (x >> (32 - n)) : x;
}

/* ---- ChaCha20 (RFC 8439) : 鍵展開用の疑似乱数 ---- */
#define CW_QR(a, b, c, d)                       \
    a += b; d ^= a; d = cw_rotl(d, 16);         \
    c += d; b ^= c; b = cw_rotl(b, 12);         \
    a += b; d ^= a; d = cw_rotl(d, 8);          \
    c += d; b ^= c; b = cw_rotl(b, 7);

static uint32_t cw_ld32(const uint8_t *p)
{
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static void cw_st32(uint8_t *p, uint32_t v)
{
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}

static void cw_chacha_block(const uint8_t key[32], uint32_t ctr, const uint8_t nonce[12], uint8_t out[64])
{
    uint32_t st[16], x[16];
    st[0] = 0x61707865; st[1] = 0x3320646e; st[2] = 0x79622d32; st[3] = 0x6b206574;
    for (int i = 0; i < 8; i++) st[4 + i] = cw_ld32(key + 4 * i);
    st[12] = ctr;
    for (int i = 0; i < 3; i++) st[13 + i] = cw_ld32(nonce + 4 * i);
    memcpy(x, st, sizeof x);
    for (int r = 0; r < 10; r++) {
        CW_QR(x[0], x[4], x[8],  x[12]); CW_QR(x[1], x[5], x[9],  x[13]);
        CW_QR(x[2], x[6], x[10], x[14]); CW_QR(x[3], x[7], x[11], x[15]);
        CW_QR(x[0], x[5], x[10], x[15]); CW_QR(x[1], x[6], x[11], x[12]);
        CW_QR(x[2], x[7], x[8],  x[13]); CW_QR(x[3], x[4], x[9],  x[14]);
    }
    for (int i = 0; i < 16; i++) cw_st32(out + 4 * i, x[i] + st[i]);
}

/* 鍵スケジュール: S-box 4x256語, Km 16語, Kr 16個 を ChaCha20 の出力から取る */
static void cw_init(cw_ctx *c, const uint8_t key[32])
{
    static const uint8_t nonce[12] = {'k','i','r','i','-','c','a','s','t',0,0,1};
    uint8_t blk[64];
    uint32_t ctr = 0;
    int pos = 64;
#define CW_NEXT32(dst)                                              \
    do {                                                            \
        if (pos == 64) { cw_chacha_block(key, ctr++, nonce, blk); pos = 0; } \
        (dst) = cw_ld32(blk + pos); pos += 4;                       \
    } while (0)
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 256; j++) CW_NEXT32(c->S[i][j]);
    for (int r = 0; r < CW_ROUNDS; r++) CW_NEXT32(c->Km[r]);
    for (int r = 0; r < CW_ROUNDS; r++) {
        uint32_t t; CW_NEXT32(t);
        c->Kr[r] = (uint8_t)(t & 31);
    }
#undef CW_NEXT32
    memset(blk, 0, sizeof blk);
}

/* CAST-128 の F (タイプ1/2/3) を1語に適用 */
static uint32_t cw_f1(const cw_ctx *c, int r, uint32_t d)
{
    uint32_t I;
    switch (r % 3) {
    case 0:  I = cw_rotl(c->Km[r] + d, c->Kr[r]); break;
    case 1:  I = cw_rotl(c->Km[r] ^ d, c->Kr[r]); break;
    default: I = cw_rotl(c->Km[r] - d, c->Kr[r]); break;
    }
    uint32_t a = c->S[0][(I >> 24) & 255], b = c->S[1][(I >> 16) & 255];
    uint32_t cc = c->S[2][(I >> 8) & 255], dd = c->S[3][I & 255];
    switch (r % 3) {
    case 0:  return ((a ^ b) - cc) + dd;
    case 1:  return ((a - b) + cc) ^ dd;
    default: return ((a + b) ^ cc) - dd;
    }
}

/* 幅広版 F: R の8語を語間で混ぜてから各語に cw_f1 */
static void cw_F(const cw_ctx *c, int r, const uint32_t R[CW_HALFW], uint32_t out[CW_HALFW])
{
    for (int i = 0; i < CW_HALFW; i++) {
        uint32_t d = R[i]
                   ^ cw_rotl(R[(i + 1) & 7], 11)
                   ^ cw_rotl(R[(i + 3) & 7], 21)
                   ^ cw_rotl(R[(i + 6) & 7], 5);
        out[i] = cw_f1(c, r, d);
    }
}

static void cw_encrypt(const cw_ctx *c, const uint8_t in[CW_BLOCK], uint8_t out[CW_BLOCK])
{
    uint32_t L[CW_HALFW], R[CW_HALFW], T[CW_HALFW], N[CW_HALFW];
    for (int i = 0; i < CW_HALFW; i++) { L[i] = cw_ld32(in + 4 * i); R[i] = cw_ld32(in + 32 + 4 * i); }
    for (int r = 0; r < CW_ROUNDS; r++) {
        cw_F(c, r, R, T);
        for (int i = 0; i < CW_HALFW; i++) N[i] = L[i] ^ T[i];
        memcpy(L, R, sizeof L);
        memcpy(R, N, sizeof R);
    }
    for (int i = 0; i < CW_HALFW; i++) { cw_st32(out + 4 * i, L[i]); cw_st32(out + 32 + 4 * i, R[i]); }
}

static void cw_decrypt(const cw_ctx *c, const uint8_t in[CW_BLOCK], uint8_t out[CW_BLOCK])
{
    uint32_t L[CW_HALFW], R[CW_HALFW], T[CW_HALFW], P[CW_HALFW];
    for (int i = 0; i < CW_HALFW; i++) { L[i] = cw_ld32(in + 4 * i); R[i] = cw_ld32(in + 32 + 4 * i); }
    for (int r = CW_ROUNDS - 1; r >= 0; r--) {
        /* 暗号化: L' = R, R' = L ^ F(R)  =>  R = L', L = R' ^ F(L') */
        cw_F(c, r, L, T);
        for (int i = 0; i < CW_HALFW; i++) P[i] = R[i] ^ T[i];
        memcpy(R, L, sizeof R);
        memcpy(L, P, sizeof L);
    }
    for (int i = 0; i < CW_HALFW; i++) { cw_st32(out + 4 * i, L[i]); cw_st32(out + 32 + 4 * i, R[i]); }
}

/* ---- SHA-256 (FIPS 180-4): Goppa多項式 g から CAST層の鍵を導出するための KDF ---- */
static uint32_t cw_ror(uint32_t x, unsigned n) { return (x >> n) | (x << (32 - n)); }

static void cw_sha256(const uint8_t *msg, size_t len, uint8_t out[32])
{
    static const uint32_t k[64] = {
        0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
        0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
        0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
        0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
        0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
        0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
        0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
        0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2 };
    uint32_t hs[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
    size_t total = ((len + 9 + 63) / 64) * 64;
    for (size_t off = 0; off < total; off += 64) {
        uint8_t b[64];
        for (int i = 0; i < 64; i++) {
            size_t p = off + i;
            if (p < len) b[i] = msg[p];
            else if (p == len) b[i] = 0x80;
            else if (p >= total - 8) b[i] = (uint8_t)(((uint64_t)len * 8) >> (8 * (total - 1 - p)));
            else b[i] = 0;
        }
        uint32_t w[64];
        for (int i = 0; i < 16; i++)
            w[i] = ((uint32_t)b[4*i] << 24) | ((uint32_t)b[4*i+1] << 16) | ((uint32_t)b[4*i+2] << 8) | b[4*i+3];
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = cw_ror(w[i-15],7) ^ cw_ror(w[i-15],18) ^ (w[i-15] >> 3);
            uint32_t s1 = cw_ror(w[i-2],17) ^ cw_ror(w[i-2],19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=hs[0],bb=hs[1],c=hs[2],d=hs[3],e=hs[4],f=hs[5],g=hs[6],hh=hs[7];
        for (int i = 0; i < 64; i++) {
            uint32_t t1 = hh + (cw_ror(e,6)^cw_ror(e,11)^cw_ror(e,25)) + ((e&f)^(~e&g)) + k[i] + w[i];
            uint32_t t2 = (cw_ror(a,2)^cw_ror(a,13)^cw_ror(a,22)) + ((a&bb)^(a&c)^(bb&c));
            hh=g; g=f; f=e; e=d+t1; d=c; c=bb; bb=a; a=t1+t2;
        }
        hs[0]+=a; hs[1]+=bb; hs[2]+=c; hs[3]+=d; hs[4]+=e; hs[5]+=f; hs[6]+=g; hs[7]+=hh;
    }
    for (int i = 0; i < 8; i++) {
        out[4*i]=(uint8_t)(hs[i]>>24); out[4*i+1]=(uint8_t)(hs[i]>>16);
        out[4*i+2]=(uint8_t)(hs[i]>>8); out[4*i+3]=(uint8_t)hs[i];
    }
}

/* g[0..n-1] (16bit係数) から CAST層の鍵を導出: SHA-256("kiri-cast-key-v1" || g の係数(LE)) */
static void cw_key_from_poly(const unsigned short *g, int n, uint8_t key[32])
{
    static const char tag[] = "kiri-cast-key-v1";
    size_t tl = sizeof tag - 1, len = tl + 2 * (size_t)n;
    uint8_t buf[sizeof tag - 1 + 2 * 4096];
    if (n > 4096) n = 4096, len = tl + 2 * (size_t)n;
    memcpy(buf, tag, tl);
    for (int i = 0; i < n; i++) { buf[tl + 2*i] = (uint8_t)(g[i] & 255); buf[tl + 2*i + 1] = (uint8_t)(g[i] >> 8); }
    cw_sha256(buf, len, key);
    memset(buf, 0, len);
}

#endif /* CAST_WIDE_H */
