/* 巡回多項式の積: (a * b) mod (X^N - 1), 係数は mod N */
vec vmul_cyc(vec a, vec b)
{
    vec c = {0};
    int k = deg(a);
    int l = deg(b);

    for (int i = 0; i <= k; i++)
    {
        if (a.x[i] == 0)
            continue;
        for (int j = 0; j <= l; j++)
        {
            if (b.x[j] == 0)
                continue;
            int idx = (i + j) % N;
            c.x[idx] = (unsigned short)((c.x[idx] + a.x[i] * b.x[j]) % N);
        }
    }
    return c;
}

/* 復号テスト: 巡回畳み込みで v - u*y を作り、synd -> bm_itr -> chen に通す */
void verify_full_decoding(void)
{
    const int max_deg = N - 1;
    const int w_x  = 1;
    const int w_y  = 1;
    const int w_r1 = 1;
    const int w_r2 = 1;
    const int w_e  = 2;

    /* 1. 鍵生成（公開鍵 h, s = x + h*y / 秘密鍵 x, y） */
    vec h = rand_poly(max_deg);
    vec x = rand_sparse_poly(max_deg, w_x);
    vec y = rand_sparse_poly(max_deg, w_y);
    vec s = vadd(x, vmul_cyc(h, y));

    /* 2. 暗号化（m = 0 として純粋なエラー訂正を検証） */
    vec r1 = rand_sparse_poly(max_deg, w_r1);
    vec r2 = rand_sparse_poly(max_deg, w_r2);
    vec e  = rand_sparse_poly(max_deg, w_e);

    vec u = vadd(r1, vmul_cyc(h, r2));
    vec v = vadd(vmul_cyc(s, r2), e);

    /* 3. 秘密鍵 y で v - u*y を計算 */
    vec err_total = vsub(v, vmul_cyc(u, y));
    vec expected  = vadd(vsub(vmul_cyc(x, r2), vmul_cyc(r1, y)), e);

    int wt_total = vweight(err_total);
    printf("[FULL DECODE CHECK]\n");
    printf("  wt(v - u*y) = %d (T = %d)\n", wt_total, T);

    if (!veq(err_total, expected))
    {
        printf("  [NG] 巡回環上でも恒等式が一致しません。\n");
        return;
    }
    if (wt_total > T)
    {
        printf("  [SKIP] wt(err_total) > T のため訂正能力を超えています。\n");
        return;
    }

    /* 4. 実際のエラー位置を表示 */
    printf("  実際のエラー位置: ");
    for (int i = 0; i < N; i++)
    {
        if (err_total.x[i] > 0)
            printf("%d ", i);
    }
    printf("\n");

    /* 5. シンドローム計算 -> BM法 -> Chien探索 */
    OP syn_pol = synd(err_total.x, K);
    vec syn_vec = o2v(syn_pol);

    ymo bm = bm_itr(syn_vec.x);
    printf("  Chien探索の結果:\n");
    vec found = chen(bm.f);
    (void)found;
}