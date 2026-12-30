/*
 * q_hqc_cab.c
 *
 * Educational prototype: q-ary HQC-shaped masking plus a list decoder for a
 * genuine one-point AG code on the C_ab curve  y^64 + y = x^5  over GF(4096).
 *
 * This curve is a Galois quotient of the Hermitian curve over GF(64^2):
 *   genus g = (64-1)(5-1)/2 = 126
 *   affine points = 20224 (+1 at infinity) = 20225 = Hasse-Weil-Serre bound
 * i.e. it is a MAXIMAL curve (verified by direct point enumeration below).
 *
 * Code: dimension k=2 one-point code, basis {1, y}, evaluated at a subset of
 * n of the curve's rational points:  c_P = msg0 + msg1 * y(P).
 * (For fixed y-value, at most 5 points P share it, since x -> x^5 is at most
 *  5-to-1; so this k=2 code has large minimum distance, same role as the
 *  RS[n,2] code used previously, but now the length n can exceed q+1=4097
 *  because the points live on a curve of positive genus, not a line.)
 *
 * The HQC-shaped masking (ring GF(4096)[X]/(X^n-1), s=x+h*y_key, u=r1+h*r2,
 * v=C(r2)+s*r2+e, message embedded as r2's two symbols) is identical in
 * structure to the RS[256,2] version from the previous step; only the code
 * (evaluation points + basis) changed.
 *
 * This is NOT a secure encryption scheme. No IND-CPA/security claim is made.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define QFIELD 4096
#define MASK 0x0fff
#define RED  0x1053
#define KDIM 2

typedef uint16_t gf;

static uint32_t rng_state = 1;
static uint32_t rnd32(void){ rng_state^=rng_state<<13; rng_state^=rng_state>>17; rng_state^=rng_state<<5; return rng_state; }
static gf rndgf(void){ return (gf)(rnd32()&MASK); }
static gf gf_mul(gf a,gf b){ uint32_t aa=a,bb=b,r=0; for(int i=0;i<12;i++){ if(bb&1u) r^=aa; bb>>=1; aa<<=1; if(aa&0x1000u) aa^=RED; } return (gf)(r&MASK); }
static gf gf_pow(gf a,unsigned e){ gf r=1; while(e){ if(e&1u) r=gf_mul(r,a); a=gf_mul(a,a); e>>=1; } return r; }
static gf gf_inv(gf a){ return a? gf_pow(a,4094) : 0; }
static gf gf_div(gf a,gf b){ return gf_mul(a,gf_inv(b)); }

/* ---------- curve point enumeration: y^64+y=x^5 over GF(4096) ---------- */
static gf Lmap(gf y){ return gf_pow(y,64) ^ y; }
static gf Mcol[12];
static void build_matrix(void){ for(int i=0;i<12;i++) Mcol[i]=Lmap((gf)(1u<<i)); }

static int solve_L(gf c, gf *y0, gf kbasis[12], int *kdim){
    int A[12][13];
    for(int r=0;r<12;r++){ for(int cc=0;cc<12;cc++) A[r][cc]=(Mcol[cc]>>r)&1; A[r][12]=(c>>r)&1; }
    int pivcol[12]; for(int i=0;i<12;i++) pivcol[i]=-1;
    int row=0;
    for(int col=0; col<12 && row<12; col++){
        int piv=-1; for(int r=row;r<12;r++) if(A[r][col]){piv=r;break;}
        if(piv<0) continue;
        if(piv!=row){ for(int cc=0;cc<13;cc++){ int t=A[row][cc]; A[row][cc]=A[piv][cc]; A[piv][cc]=t; } }
        for(int r=0;r<12;r++) if(r!=row && A[r][col]){ for(int cc=0;cc<13;cc++) A[r][cc]^=A[row][cc]; }
        pivcol[row]=col; row++;
    }
    int rank=row;
    for(int r=rank;r<12;r++) if(A[r][12]) return 0;
    int is_piv[12]={0}; for(int r=0;r<rank;r++) is_piv[pivcol[r]]=1;
    gf y0v=0; for(int r=0;r<rank;r++) if(A[r][12]) y0v |= (1u<<pivcol[r]);
    *y0=y0v;
    int kd=0;
    for(int f=0; f<12; f++){
        if(is_piv[f]) continue;
        gf kv=(1u<<f);
        for(int r=0;r<rank;r++) if(A[r][f]) kv ^= (1u<<pivcol[r]);
        /* note: back-substitution sign is XOR either way in char 2 */
        kbasis[kd++]=kv;
    }
    *kdim=kd;
    return 1;
}

#define MAX_POINTS 20300
static gf PX[MAX_POINTS], PY[MAX_POINTS];
static int NPOINTS=0;

static void enumerate_curve_points(void){
    build_matrix();
    for(int x0=0; x0<QFIELD && NPOINTS<MAX_POINTS; x0++){
        gf c = gf_pow((gf)x0,5);
        gf y0; gf kbasis[12]; int kd;
        if(!solve_L(c,&y0,kbasis,&kd)) continue;
        int nroots = 1<<kd;
        for(int m=0; m<nroots && NPOINTS<MAX_POINTS; m++){
            gf yv=y0;
            for(int b=0;b<kd;b++) if((m>>b)&1) yv ^= kbasis[b];
            PX[NPOINTS]=(gf)x0; PY[NPOINTS]=yv; NPOINTS++;
        }
    }
}

/* ---------- ring GF(4096)[X]/(X^N-1), N = chosen code length (subset of points) ---------- */
static int N; /* set at runtime to the chosen subset size */
typedef struct { gf *a; } vec;
static vec vnew(void){ vec v; v.a=calloc(N,sizeof(gf)); return v; }
static void vfree(vec *v){ free(v->a); v->a=NULL; }
static void vzero(vec *v){ memset(v->a,0,sizeof(gf)*N); }
static void vadd(vec *r, const vec *a, const vec *b){ for(int i=0;i<N;i++) r->a[i]=a->a[i]^b->a[i]; }
static void vmul(vec *r, const vec *a, const vec *b){
    vec t=vnew();
    for(int i=0;i<N;i++){ if(!a->a[i]) continue; for(int j=0;j<N;j++){ if(!b->a[j]) continue; t.a[(i+j)%N]^=gf_mul(a->a[i],b->a[j]); } }
    memcpy(r->a,t.a,sizeof(gf)*N); vfree(&t);
}
static void sparse(vec *v, int weight){ vzero(v); for(int k=0;k<weight;k++){ int pos=(int)(rnd32()%N); gf val=(gf)(1+rnd32()%(QFIELD-1)); v->a[pos]^=val; } }
static int weightv(const vec *v){ int w=0; for(int i=0;i<N;i++) if(v->a[i]) w++; return w; }
static void print_vec_brief(const char *name, const vec *v){
    printf("%-10s symbol-weight=%4d  nonzero: ", name, weightv(v));
    int shown=0;
    for(int i=0;i<N;i++) if(v->a[i]){ printf("[%d]=%03x ", i, v->a[i]); if(++shown>=10){printf("...");break;} }
    if(!shown) printf("(all zero)");
    printf("\n");
}

/* ---------- the k=2 one-point C_ab code: c_P = msg0 + msg1*y(P) ---------- */
static gf CY[MAX_POINTS]; /* y-coordinates of the N chosen support points, CY[0..N-1] */

static void cab_encode(vec *c, const gf msg[KDIM]){
    for(int i=0;i<N;i++) c->a[i] = msg[0] ^ gf_mul(msg[1], CY[i]);
}
static int cab_interpolate2(const vec *t, int i0, int i1, gf msg[2]){
    gf y0=CY[i0], y1=CY[i1];
    gf t0=t->a[i0], t1=t->a[i1];
    gf dy = y0^y1;
    if(dy==0) return 0; /* two points with same y-coordinate: skip this pair */
    gf m1 = gf_div(t0^t1, dy);
    gf m0 = t0 ^ gf_mul(m1,y0);
    msg[0]=m0; msg[1]=m1;
    return 1;
}
#define MAX_LIST 4096
typedef struct { gf m[KDIM]; int dist; } candidate;
static int cab_list_decode(const vec *t, int radius, candidate out[MAX_LIST]){
    int count=0;
    for(int i0=0;i0<N-1;i0++) for(int i1=i0+1;i1<N;i1++){
        gf m[2]; if(!cab_interpolate2(t,i0,i1,m)) continue;
        int dup=0; for(int q=0;q<count;q++) if(out[q].m[0]==m[0]&&out[q].m[1]==m[1]){dup=1;break;}
        if(dup) continue;
        vec c=vnew(); cab_encode(&c,m);
        int d=0; for(int k=0;k<N;k++) if(t->a[k]!=c.a[k]) d++;
        vfree(&c);
        if(d<=radius && count<MAX_LIST){ out[count].m[0]=m[0]; out[count].m[1]=m[1]; out[count].dist=d; count++; }
    }
    return count;
}

int main(int argc, char **argv){
    unsigned seed = argc>1? (unsigned)strtoul(argv[1],NULL,0) : (unsigned)time(NULL);
    N = argc>2? atoi(argv[2]) : 600;        /* code length = subset of curve points used */
    int wkey = argc>3? atoi(argv[3]) : 6;   /* weight of x,ykey,r1 (toy-scale, not security-calibrated) */
    int we   = argc>4? atoi(argv[4]) : 2;
    int radius = argc>5? atoi(argv[5]) : -1;
    rng_state = seed? seed : 1;

    enumerate_curve_points();
    printf("Curve y^64+y=x^5 over GF(4096): genus=126, affine points found=%d (+1 at infinity)\n", NPOINTS);
    printf("Hasse-Weil-Serre bound for this genus: 20225 -> %s\n\n",
           (NPOINTS+1==20225)?"MATCHED EXACTLY (curve is maximal)":"mismatch!");

    if(N>NPOINTS){ fprintf(stderr,"requested N=%d exceeds available points %d\n",N,NPOINTS); return 1; }
    for(int i=0;i<N;i++) CY[i]=PY[i]; /* use the first N enumerated points as the code's support */

    vec x=vnew(), ykey=vnew(), h=vnew(), s=vnew(), r1=vnew(), r2=vnew(), e=vnew();
    vec hy=vnew(), hr2=vnew(), xr2=vnew(), yr1=vnew(), sr2=vnew(), u=vnew(), v=vnew(), uy=vnew(), t=vnew(), E=vnew(), tmp=vnew(), C=vnew();

    sparse(&x,wkey); sparse(&ykey,wkey); sparse(&h,30);
    vmul(&hy,&h,&ykey); vadd(&s,&x,&hy);              /* s = x + h*ykey (public key) */
    sparse(&r1,wkey); sparse(&e,we);

    gf r2a=rndgf(), r2b=rndgf();
    vzero(&r2); r2.a[0]=r2a; r2.a[1]=r2b;              /* plaintext = (r2a,r2b) */
    gf message[KDIM]={r2a,r2b};
    cab_encode(&C,message);

    vmul(&hr2,&h,&r2); vadd(&u,&r1,&hr2);              /* u = r1 + h*r2 */
    vmul(&sr2,&s,&r2); vadd(&tmp,&C,&sr2); vadd(&v,&tmp,&e); /* v = C(r2) + s*r2 + e */

    vmul(&uy,&u,&ykey); vadd(&t,&v,&uy);               /* t = v + u*ykey (char 2) */
    vmul(&xr2,&x,&r2); vmul(&yr1,&ykey,&r1); vadd(&E,&xr2,&yr1); vadd(&E,&E,&e);

    if(radius<0) radius = weightv(&E);

    printf("========== PARAMETERS ==========\n");
    printf("code length N=%d (subset of the curve's %d points), k=%d, wx=wykey=wr1=%d, we=%d\n\n",
           N,NPOINTS,KDIM,wkey,we);

    printf("========== PLAINTEXT ==========\n");
    printf("r2 = (%03x, %03x)\n\n", r2a, r2b);

    printf("========== PUBLIC KEY ==========\n");
    print_vec_brief("h",&h); print_vec_brief("s",&s); printf("\n");

    printf("========== SECRET KEY ==========\n");
    print_vec_brief("x",&x); print_vec_brief("ykey",&ykey); printf("\n");

    printf("========== CIPHERTEXT c=(u,v) ==========\n");
    print_vec_brief("u",&u); print_vec_brief("v",&v); printf("\n");

    vadd(&tmp,&C,&E);
    int identity_ok = (memcmp(tmp.a,t.a,sizeof(gf)*N)==0);
    printf("identity check  t = C(r2) + E : %s\n", identity_ok?"PASS":"FAIL");
    printf("residual weight(E) = %d / %d  (decode radius used = %d)\n\n", weightv(&E), N, radius);
    if(!identity_ok){ fprintf(stderr,"ERROR: algebra broken\n"); return 1; }

    candidate list[MAX_LIST];
    int count = cab_list_decode(&t, radius, list);
    printf("list decoder: %d candidate(s) within radius %d\n", count, radius);
    int best=N+1, best_count=0, is_best=0;
    for(int i=0;i<count;i++){
        if(list[i].dist<best){best=list[i].dist;best_count=1;}
        else if(list[i].dist==best) best_count++;
    }
    gf rec[2]={0,0}; int rec_ok=0;
    for(int i=0;i<count;i++){
        if(list[i].dist!=best) continue;
        if(best_count==1){ rec[0]=list[i].m[0]; rec[1]=list[i].m[1]; rec_ok=1; }
        if(list[i].m[0]==r2a && list[i].m[1]==r2b) is_best=1;
    }
    printf("\n========== DECRYPTION RESULT ==========\n");
    printf("original  r2 = (%03x,%03x)\n", r2a, r2b);
    if(rec_ok) printf("recovered r2 = (%03x,%03x)\n", rec[0], rec[1]);
    else printf("recovered r2 = (not uniquely recovered)\n");
    int match = rec_ok && rec[0]==r2a && rec[1]==r2b;
    printf("unique-best recovery matches plaintext: %s\n", match?"PASS":"FAIL");
    (void)is_best;

    return match?0:1;
}
