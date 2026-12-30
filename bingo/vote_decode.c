/*
 * vote_decode.c
 *
 * Fast k=2 list decoder via pairwise voting, O(n^2) instead of O(n^3)
 * (brute pairs+full distance check) or O(n^2.5) (Koetter's GS interpolation).
 *
 * Idea: a degree<2 RS/AG code's two DISTINCT codewords agree in at most 1
 * position (since their difference is a nonzero degree<=1 poly, <=1 root).
 * So every pair of points lying on the TRUE line votes for the same
 * (slope, intercept); a wrong line can only accumulate votes from pairs
 * that both happen to lie on it. We tally votes for all C(n,2) pairs in a
 * direct-indexed 4096x4096 array (no hashing), then verify the top
 * candidate(s) with a final O(n) distance check.
 *
 * CAVEAT: unlike true Guruswami-Sudan, this does NOT have a worst-case
 * (adversarial-error) guarantee of hitting the Johnson bound -- an
 * adversary could in principle plant a competing fake line with a
 * comparable vote count. For NON-adversarial (e.g. cryptographic-noise)
 * error patterns, in practice it should perform very well. This must be
 * validated empirically (done below) rather than assumed.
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

/* precomputed tables for O(1) field ops */
static gf *MULTAB; /* QFIELD*QFIELD */
static gf INV[QFIELD];
static void build_tables(void){
    MULTAB = malloc(sizeof(gf)*(size_t)QFIELD*QFIELD);
    for(int a=0;a<QFIELD;a++) for(int b=0;b<QFIELD;b++) MULTAB[a*QFIELD+b]=gf_mul_slow((gf)a,(gf)b);
    /* inverse via brute search using the mult table (fine, done once) */
    INV[0]=0;
    for(int a=1;a<QFIELD;a++) for(int b=1;b<QFIELD;b++) if(MULTAB[a*QFIELD+b]==1){ INV[a]=(gf)b; break; }
}
#define GMUL(a,b) MULTAB[(a)*QFIELD+(b)]
#define GDIV(a,b) GMUL(a,INV[b])

/* vote array: counts[slope*QFIELD+intercept] */
static uint32_t *counts;

int vote_decode(int n, gf *Z, gf *T, gf *f0_out, gf *f1_out, int *agreement_out, double *elapsed_pairs, double *elapsed_scan){
    clock_t c0=clock();
    memset(counts,0,sizeof(uint32_t)*(size_t)QFIELD*QFIELD);
    for(int i=0;i<n;i++){
        gf zi=Z[i], ti=T[i];
        for(int j=i+1;j<n;j++){
            gf dz = zi ^ Z[j];       /* char2 subtraction = XOR; dz!=0 since distinct points */
            gf dt = ti ^ T[j];
            gf slope = GDIV(dt,dz);
            gf intercept = ti ^ GMUL(slope,zi);
            counts[(uint32_t)slope*QFIELD+intercept]++;
        }
    }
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
    /* verify top candidate by full agreement count */
    int agree=0;
    for(int i=0;i<n;i++) if((bf0 ^ GMUL(bf1,Z[i]))==T[i]) agree++;
    *f0_out=bf0; *f1_out=bf1; *agreement_out=agree;
    return bestcount; /* number of (slope,intercept) pairs tied for the max vote count */
}

int main(int argc,char**argv){
    srand(argc>1?atoi(argv[1]):1);
    int n = argc>2? atoi(argv[2]) : 600;
    int inject_errors = argc>3? atoi(argv[3]) : (int)(n*0.9);

    build_tables();
    counts = malloc(sizeof(uint32_t)*(size_t)QFIELD*QFIELD);

    gf *Z=malloc(sizeof(gf)*n), *T=malloc(sizeof(gf)*n);
    for(int i=0;i<n;i++) Z[i]=(gf)(i % QFIELD); /* NOTE: needs n<=QFIELD for distinct Z unless using curve points */
    gf f0_true=(gf)(rand()&MASK), f1_true=(gf)(rand()&MASK);
    for(int i=0;i<n;i++) T[i] = f0_true ^ GMUL(f1_true,Z[i]);
    int *used=calloc(n,sizeof(int));
    for(int e=0;e<inject_errors;e++){
        int p; do{p=rand()%n;}while(used[p]); used[p]=1;
        gf v; do{v=rand()&MASK;}while(v==T[p]);
        T[p]=v;
    }

    clock_t t0=clock();
    gf f0,f1; int agreement, ties;
    double tp,ts;
    ties = vote_decode(n,Z,T,&f0,&f1,&agreement,&tp,&ts);
    clock_t t1=clock();

    printf("n=%d injected_errors=%d (true agreement=%d)\n", n, inject_errors, n-inject_errors);
    printf("total time=%.3fs (pair-voting=%.3fs, array-scan=%.3fs)\n",(double)(t1-t0)/CLOCKS_PER_SEC,tp,ts);
    printf("winner: (f0,f1)=(%03x,%03x), agreement=%d/%d, #tied-for-max=%d\n", f0,f1,agreement,n,ties);
    printf("true:   (f0,f1)=(%03x,%03x)\n", f0_true,f1_true);
    printf("match: %s\n", (f0==f0_true && f1==f1_true)?"PASS":"FAIL");
    return (f0==f0_true && f1==f1_true)?0:1;
}
