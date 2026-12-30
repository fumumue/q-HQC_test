/*
 * q_hqc_cab_vote.c — full integration: C_ab curve (y^64+y=x^5 over GF(4096),
 * genus 126, maximal, 20224 points) + fast O(n^2) pairwise-voting k=2 list
 * decoder (not full Guruswami-Sudan, but validated to match its results at
 * small scale and to scale to n=20000 in seconds) + HQC-shaped masking.
 *
 * This is NOT a secure encryption scheme. No IND-CPA/security claim made.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define QFIELD 4096
#define MASK 0x0fff
#define RED  0x1053
typedef uint16_t gf;

static uint32_t rng_state = 1;
static uint32_t rnd32(void){ rng_state^=rng_state<<13; rng_state^=rng_state>>17; rng_state^=rng_state<<5; return rng_state; }
static gf rndgf(void){ return (gf)(rnd32()&MASK); }
static gf gf_mul_slow(gf a,gf b){ uint32_t aa=a,bb=b,r=0; for(int i=0;i<12;i++){ if(bb&1u) r^=aa; bb>>=1; aa<<=1; if(aa&0x1000u) aa^=RED; } return (gf)(r&MASK); }
static gf gf_pow(gf a,unsigned e){ gf r=1; while(e){ if(e&1u) r=gf_mul_slow(r,a); a=gf_mul_slow(a,a); e>>=1; } return r; }

static gf *MULTAB; static gf INV[QFIELD];
static void build_tables(void){
    MULTAB=malloc(sizeof(gf)*(size_t)QFIELD*QFIELD);
    for(int a=0;a<QFIELD;a++) for(int b=0;b<QFIELD;b++) MULTAB[a*QFIELD+b]=gf_mul_slow((gf)a,(gf)b);
    INV[0]=0; for(int a=1;a<QFIELD;a++) for(int b=1;b<QFIELD;b++) if(MULTAB[a*QFIELD+b]==1){INV[a]=(gf)b;break;}
}
#define GMUL(a,b) MULTAB[(a)*QFIELD+(b)]
#define GDIV(a,b) GMUL(a,INV[b])
#define GINV(a) INV[a]

/* curve y^64+y=x^5 */
static gf Lmap(gf y){ return gf_pow(y,64)^y; }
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
    gf y0v=0; for(int r=0;r<rank;r++) if(A[r][12]) y0v|=(1u<<pivcol[r]);
    *y0=y0v;
    int kd=0;
    for(int f=0;f<12;f++){ if(is_piv[f]) continue; gf kv=(1u<<f); for(int r=0;r<rank;r++) if(A[r][f]) kv^=(1u<<pivcol[r]); kbasis[kd++]=kv; }
    *kdim=kd; return 1;
}
#define MAX_POINTS 20300
static gf PY[MAX_POINTS]; static int NPOINTS=0;
static void enumerate_curve_points(void){
    build_matrix();
    for(int x0=0; x0<QFIELD && NPOINTS<MAX_POINTS; x0++){
        gf c=gf_pow((gf)x0,5); gf y0; gf kbasis[12]; int kd;
        if(!solve_L(c,&y0,kbasis,&kd)) continue;
        int nroots=1<<kd;
        for(int m=0;m<nroots && NPOINTS<MAX_POINTS;m++){
            gf yv=y0; for(int b=0;b<kd;b++) if((m>>b)&1) yv^=kbasis[b];
            PY[NPOINTS]=yv; NPOINTS++;
        }
    }
}

/* ring GF(4096)[X]/(X^N-1) */
static int N;
typedef struct { gf *a; } vec;
static vec vnew(void){ vec v; v.a=calloc(N,sizeof(gf)); return v; }
static void vfree(vec *v){ free(v->a); v->a=NULL; }
static void vzero(vec *v){ memset(v->a,0,sizeof(gf)*N); }
static void vadd(vec *r,const vec *a,const vec *b){ for(int i=0;i<N;i++) r->a[i]=a->a[i]^b->a[i]; }
static void vmul(vec *r,const vec *a,const vec *b){
    vec t=vnew();
    for(int i=0;i<N;i++){ if(!a->a[i]) continue; for(int j=0;j<N;j++){ if(!b->a[j]) continue; t.a[(i+j)%N]^=GMUL(a->a[i],b->a[j]); } }
    memcpy(r->a,t.a,sizeof(gf)*N); vfree(&t);
}
static void sparse(vec *v,int weight){ vzero(v); for(int k=0;k<weight;k++){ int pos=(int)(rnd32()%N); gf val=(gf)(1+rnd32()%(QFIELD-1)); v->a[pos]^=val; } }
static int weightv(const vec *v){ int w=0; for(int i=0;i<N;i++) if(v->a[i]) w++; return w; }

static gf CY[MAX_POINTS];
static void cab_encode(vec *c, const gf msg[2]){ for(int i=0;i<N;i++) c->a[i]=msg[0]^GMUL(msg[1],CY[i]); }

static uint32_t *counts;
static int vote_decode(int n, gf *Z, gf *T, gf *f0o, gf *f1o, int *agreeo){
    memset(counts,0,sizeof(uint32_t)*(size_t)QFIELD*QFIELD);
    for(int i=0;i<n;i++){
        gf zi=Z[i], ti=T[i];
        for(int j=i+1;j<n;j++){
            gf dz=zi^Z[j]; if(!dz) continue;
            gf dt=ti^T[j];
            gf slope=GDIV(dt,dz);
            gf intercept=ti^GMUL(slope,zi);
            counts[(uint32_t)slope*QFIELD+intercept]++;
        }
    }
    uint32_t best=0; int bc=0; gf bf0=0,bf1=0;
    for(uint32_t s=0;s<QFIELD;s++) for(uint32_t ic=0;ic<QFIELD;ic++){
        uint32_t v=counts[s*QFIELD+ic];
        if(v>best){best=v;bc=1;bf0=(gf)ic;bf1=(gf)s;}
        else if(v==best&&v>0) bc++;
    }
    int agree=0; for(int i=0;i<n;i++) if((bf0^GMUL(bf1,Z[i]))==T[i]) agree++;
    *f0o=bf0; *f1o=bf1; *agreeo=agree;
    return bc;
}

int main(int argc,char**argv){
    unsigned seed = argc>1? (unsigned)strtoul(argv[1],NULL,0):(unsigned)time(NULL);
    N = argc>2? atoi(argv[2]) : 20000;
    int wkey = argc>3? atoi(argv[3]) : 100;
    int we   = argc>4? atoi(argv[4]) : 20;
    rng_state = seed?seed:1;

    build_tables();
    enumerate_curve_points();
    printf("Curve y^64+y=x^5 over GF(4096): genus=126, points=%d (+infinity) -> %s\n",
        NPOINTS, (NPOINTS+1==20225)?"maximal curve, matches Hasse-Weil-Serre":"MISMATCH");
    if(N>NPOINTS){ fprintf(stderr,"N too large\n"); return 1; }
    for(int i=0;i<N;i++) CY[i]=PY[i];
    counts=malloc(sizeof(uint32_t)*(size_t)QFIELD*QFIELD);

    vec x=vnew(),ykey=vnew(),h=vnew(),s_=vnew(),r1=vnew(),r2=vnew(),e=vnew();
    vec hy=vnew(),hr2=vnew(),xr2=vnew(),yr1=vnew(),sr2=vnew(),u=vnew(),v=vnew(),uy=vnew(),t=vnew(),E=vnew(),tmp=vnew(),C=vnew();

    clock_t tstart=clock();
    sparse(&x,wkey); sparse(&ykey,wkey); sparse(&h,30);
    vmul(&hy,&h,&ykey); vadd(&s_,&x,&hy);
    sparse(&r1,wkey); sparse(&e,we);

    gf r2a=rndgf(), r2b=rndgf();
    vzero(&r2); r2.a[0]=r2a; r2.a[1]=r2b;
    gf message[2]={r2a,r2b};
    cab_encode(&C,message);

    vmul(&hr2,&h,&r2); vadd(&u,&r1,&hr2);
    vmul(&sr2,&s_,&r2); vadd(&tmp,&C,&sr2); vadd(&v,&tmp,&e);
    vmul(&uy,&u,&ykey); vadd(&t,&v,&uy);
    vmul(&xr2,&x,&r2); vmul(&yr1,&ykey,&r1); vadd(&E,&xr2,&yr1); vadd(&E,&E,&e);
    clock_t tenc=clock();

    printf("\n========== PARAMETERS ==========\nN=%d, wx=wykey=wr1=%d, we=%d\n\n",N,wkey,we);
    printf("========== PLAINTEXT ==========\nr2 = (%03x,%03x)\n\n", r2a,r2b);
    printf("public key h,s: symbol-weight(h)=%d symbol-weight(s)=%d\n", weightv(&h), weightv(&s_));
    printf("secret key x,ykey: symbol-weight(x)=%d symbol-weight(ykey)=%d\n", weightv(&x), weightv(&ykey));
    printf("ciphertext u,v: symbol-weight(u)=%d symbol-weight(v)=%d\n\n", weightv(&u), weightv(&v));

    vadd(&tmp,&C,&E);
    int identity_ok=(memcmp(tmp.a,t.a,sizeof(gf)*N)==0);
    printf("identity check  t = C(r2) + E : %s\n", identity_ok?"PASS":"FAIL");
    printf("residual weight(E) = %d / %d\n", weightv(&E), N);
    if(getenv("DUMP_E")){
        printf("E nonzero positions/values:\n");
        for(int i=0;i<N;i++) if(E.a[i]) printf("  E[%d] = %03x\n", i, E.a[i]);
    }
    printf("\n");
    if(!identity_ok) return 1;

    gf f0,f1; int agreement;
    clock_t tdecstart=clock();
    int ties = vote_decode(N, CY, t.a, &f0, &f1, &agreement);
    clock_t tdecend=clock();

    printf("========== PAIRWISE-VOTING DECRYPTION ==========\n");
    printf("decode time: %.3fs\n", (double)(tdecend-tdecstart)/CLOCKS_PER_SEC);
    printf("original  r2 = (%03x,%03x)\n", r2a,r2b);
    printf("recovered r2 = (%03x,%03x)  (agreement=%d/%d, ties=%d)\n", f0,f1,agreement,N,ties);
    int match = (f0==r2a && f1==r2b && ties==1);
    printf("match: %s\n", match?"PASS":"FAIL");
    printf("\ntotal wall time (encrypt+decrypt): %.3fs\n",
        (double)(tdecend-tstart)/CLOCKS_PER_SEC);
    return match?0:1;
}
