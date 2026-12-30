/*
 * vote_decode_cab.c — pairwise-voting k=2 list decoder, using real points
 * of the maximal C_ab curve y^64+y=x^5 over GF(4096) (genus 126, 20224
 * affine points), so that n can exceed q+1=4097.
 *
 * Points can share a y-coordinate (up to 5 share one, since x->x^5 is
 * 5-to-1), so pairs with equal Y are skipped (undefined slope).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define QFIELD 4096
#define MASK 0x0fff
#define RED 0x1053
typedef uint16_t gf;

static gf gf_mul_slow(gf a,gf b){ uint32_t aa=a,bb=b,r=0; for(int i=0;i<12;i++){ if(bb&1u) r^=aa; bb>>=1; aa<<=1; if(aa&0x1000u) aa^=RED; } return (gf)(r&MASK); }
static gf gf_pow(gf a,unsigned e){ gf r=1; while(e){ if(e&1u) r=gf_mul_slow(r,a); a=gf_mul_slow(a,a); e>>=1; } return r; }

static gf *MULTAB;
static gf INV[QFIELD];
static void build_tables(void){
    MULTAB = malloc(sizeof(gf)*(size_t)QFIELD*QFIELD);
    for(int a=0;a<QFIELD;a++) for(int b=0;b<QFIELD;b++) MULTAB[a*QFIELD+b]=gf_mul_slow((gf)a,(gf)b);
    INV[0]=0;
    for(int a=1;a<QFIELD;a++) for(int b=1;b<QFIELD;b++) if(MULTAB[a*QFIELD+b]==1){ INV[a]=(gf)b; break; }
}
#define GMUL(a,b) MULTAB[(a)*QFIELD+(b)]
#define GDIV(a,b) GMUL(a,INV[b])

/* ---------- curve y^64+y=x^5 over GF(4096): point enumeration ---------- */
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
        kbasis[kd++]=kv;
    }
    *kdim=kd;
    return 1;
}
#define MAX_POINTS 20300
static gf PY[MAX_POINTS];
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
            PY[NPOINTS]=yv; NPOINTS++;
        }
    }
}

static uint32_t *counts;

int vote_decode(int n, gf *Z, gf *T, gf *f0_out, gf *f1_out, int *agreement_out, long *skipped_pairs, double *elapsed_pairs, double *elapsed_scan){
    clock_t c0=clock();
    memset(counts,0,sizeof(uint32_t)*(size_t)QFIELD*QFIELD);
    long skipped=0;
    for(int i=0;i<n;i++){
        gf zi=Z[i], ti=T[i];
        for(int j=i+1;j<n;j++){
            gf dz = zi ^ Z[j];
            if(dz==0){ skipped++; continue; } /* points share a y-coordinate on the curve */
            gf dt = ti ^ T[j];
            gf slope = GDIV(dt,dz);
            gf intercept = ti ^ GMUL(slope,zi);
            counts[(uint32_t)slope*QFIELD+intercept]++;
        }
    }
    *skipped_pairs=skipped;
    clock_t c1=clock();
    uint32_t best=0; int bestcount=0; gf bf0=0,bf1=0;
    for(uint32_t s=0;s<QFIELD;s++) for(uint32_t ic=0;ic<QFIELD;ic++){
        uint32_t v=counts[s*QFIELD+ic];
        if(v>best){ best=v; bestcount=1; bf0=(gf)ic; bf1=(gf)s; }
        else if(v==best && v>0) bestcount++;
    }
    clock_t c2=clock();
    *elapsed_pairs=(double)(c1-c0)/CLOCKS_PER_SEC;
    *elapsed_scan=(double)(c2-c1)/CLOCKS_PER_SEC;
    int agree=0;
    for(int i=0;i<n;i++) if((bf0 ^ GMUL(bf1,Z[i]))==T[i]) agree++;
    *f0_out=bf0; *f1_out=bf1; *agreement_out=agree;
    return bestcount;
}

int main(int argc,char**argv){
    srand(argc>1?atoi(argv[1]):1);
    int n = argc>2? atoi(argv[2]) : 20000;
    int inject_errors = argc>3? atoi(argv[3]) : (int)(n*0.9);

    build_tables();
    enumerate_curve_points();
    printf("curve points available: %d (using first n=%d of them as support)\n", NPOINTS, n);
    if(n>NPOINTS){ fprintf(stderr,"n too large\n"); return 1; }
    counts = malloc(sizeof(uint32_t)*(size_t)QFIELD*QFIELD);

    gf *Z=malloc(sizeof(gf)*n), *T=malloc(sizeof(gf)*n);
    for(int i=0;i<n;i++) Z[i]=PY[i];
    gf f0_true=(gf)(rand()&MASK), f1_true=(gf)(rand()&MASK);
    for(int i=0;i<n;i++) T[i] = f0_true ^ GMUL(f1_true,Z[i]);
    int *used=calloc(n,sizeof(int));
    for(int e=0;e<inject_errors;e++){
        int p; do{p=rand()%n;}while(used[p]); used[p]=1;
        gf v; do{v=rand()&MASK;}while(v==T[p]);
        T[p]=v;
    }

    clock_t t0=clock();
    gf f0,f1; int agreement, ties; long skipped;
    double tp,ts;
    ties = vote_decode(n,Z,T,&f0,&f1,&agreement,&skipped,&tp,&ts);
    clock_t t1=clock();

    printf("n=%d injected_errors=%d (true agreement=%d)\n", n, inject_errors, n-inject_errors);
    printf("total time=%.3fs (pair-voting=%.3fs, array-scan=%.3fs), skipped same-Y pairs=%ld\n",
        (double)(t1-t0)/CLOCKS_PER_SEC,tp,ts,skipped);
    printf("winner: (f0,f1)=(%03x,%03x), agreement=%d/%d, #tied-for-max=%d\n", f0,f1,agreement,n,ties);
    printf("true:   (f0,f1)=(%03x,%03x)\n", f0_true,f1_true);
    printf("match: %s\n", (f0==f0_true && f1==f1_true)?"PASS":"FAIL");
    return (f0==f0_true && f1==f1_true)?0:1;
}
