/*
 * q_hqc_cab_gs.c
 *
 * Integrated q-HQC-shaped masking + REAL Guruswami-Sudan list decoding,
 * using points of the genuine maximal C_ab curve y^64+y=x^5 over GF(4096)
 * (genus 126, verified 20224 affine points = Hasse-Weil-Serre bound).
 *
 * This replaces the brute-force O(n^3) pairwise list decoder used in
 * q_hqc_cab.c with the general-Y-degree Guruswami-Sudan algorithm
 * (interpolation with multiplicity + 2-level Roth-Ruckenstein root-finding
 * for k=2), verified in gs_rs.c to reach much closer to the Johnson bound.
 *
 * Code support points' y-coordinates play the role of the classical RS
 * "evaluation points" x_i in the GS formalism: c_P = msg0 + msg1 * y(P).
 *
 * This is NOT a secure encryption scheme. No IND-CPA/security claim is made.
 */
#include <math.h>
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

/* ---------- ring GF(4096)[X]/(X^N-1) ---------- */
static int N;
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

/* ---------- the k=2 C_ab code: c_P = msg0 + msg1*y(P) ---------- */
static gf CY[MAX_POINTS];
static void cab_encode(vec *c, const gf msg[KDIM]){ for(int i=0;i<N;i++) c->a[i] = msg[0] ^ gf_mul(msg[1], CY[i]); }

/* ---------- real Guruswami-Sudan decoder (general Y-degree, 2-level root find) ---------- */
/*
 * koetter.c — Koetter's interpolation algorithm for Guruswami-Sudan list
 * decoding (k=2 case: weighted degree (1, k-1)=(1,1)).
 *
 * Maintains l+1 module generators G_0..G_l (each a bivariate polynomial,
 * Y-degree <= l), processes points one at a time, each with s(s+1)/2 Hasse
 * derivative conditions, updating the basis incrementally. This replaces
 * the O(unknowns^3) Gaussian elimination in gs_rs.c with an O(n*s^2*l^2)
 * algorithm, making much larger n tractable.
 */
static int binom_mod2(int a,int b){ if(b<0||a<0||b>a) return 0; return ((a&b)==b)?1:0; }

#define MAXL 120      /* max Y-degree we support */
#define MAXDEG 500    /* max X-degree we support */

/* generator b: flat array, coef[b2][a] = coefficient of X^a Y^b2, at index b2*(MAXDEG+1)+a */
static gf *Gcoef[MAXL+1];

static void alloc_generators(int l){
    for(int b=0;b<=l;b++){
        Gcoef[b] = calloc((size_t)(l+1)*(MAXDEG+1), sizeof(gf));
    }
}
static void free_generators(int l){ for(int b=0;b<=l;b++){ free(Gcoef[b]); Gcoef[b]=NULL; } }
#define G(b,b2,a) Gcoef[b][(b2)*(MAXDEG+1)+(a)]

static int curdeg[MAXL+1]; /* current max X-degree actually present in generator b (across all Y-powers) */

static int wdeg(int b, int l){
    int best=-1;
    int lim = curdeg[b];
    for(int b2=0;b2<=l;b2++) for(int a=0;a<=lim;a++) if(G(b,b2,a)){
        int w=a+(KDIM-1)*b2;
        if(w>best) best=w;
    }
    return best;
}

/* Delta = Hasse_{alpha,beta} G_b evaluated at (xi,yi) */
static gf discrepancy(int b, int l, int alpha, int beta, gf xi, gf *xipow, gf yi){
    gf acc=0;
    int lim = curdeg[b];
    for(int b2=beta; b2<=l; b2++){
        if(!binom_mod2(b2,beta)) continue;
        gf inner=0;
        for(int a=alpha; a<=lim; a++){
            if(!G(b,b2,a)) continue;
            if(!binom_mod2(a,alpha)) continue;
            inner ^= gf_mul(G(b,b2,a), xipow[a-alpha]);
        }
        if(!inner) continue;
        gf term = gf_mul(inner, gf_pow(yi, b2-beta));
        acc ^= term;
    }
    return acc;
}

/* run Koetter's algorithm; returns l actually used, fills Gcoef[0..l] */
int koetter_interpolate(int n, gf *Xp, gf *Yp, int D, int s, int *Lout){
    int l=0; while( (D - (KDIM-1)*(l+1)) >= 0 ) l++;
    if(l>MAXL) l=MAXL;
    *Lout=l;
    alloc_generators(l);
    for(int b=0;b<=l;b++){ G(b,b,0)=1; curdeg[b]=0; } /* G_b(X,Y)=Y^b */

    gf xipow[MAXDEG+1];
    for(int i=0;i<n;i++){
        gf xi=Xp[i], yi=Yp[i];
        xipow[0]=1; for(int a=1;a<=MAXDEG;a++) xipow[a]=gf_mul(xipow[a-1],xi);
        for(int mu=0; mu<s; mu++){
            for(int nu=0; nu<=mu; nu++){
                int alpha=mu-nu, beta=nu;
                gf delta[MAXL+1];
                int bstar=-1, bestw=0;
                for(int b=0;b<=l;b++){
                    delta[b]=discrepancy(b,l,alpha,beta,xi,xipow,yi);
                    if(delta[b]){
                        int w=wdeg(b,l);
                        if(bstar<0 || w<bestw){ bstar=b; bestw=w; }
                    }
                }
                if(bstar<0) continue; /* already satisfied */
                gf dstar=delta[bstar];
                for(int b=0;b<=l;b++){
                    if(b==bstar || !delta[b]) continue;
                    gf db=delta[b];
                    int lim = curdeg[b]>curdeg[bstar]?curdeg[b]:curdeg[bstar];
                    /* G_b := dstar*G_b + db*G_bstar  (char2: + = xor) */
                    for(int b2=0;b2<=l;b2++) for(int a=0;a<=lim;a++){
                        gf nv = gf_mul(dstar,G(b,b2,a)) ^ gf_mul(db,G(bstar,b2,a));
                        G(b,b2,a)=nv;
                    }
                    if(lim>curdeg[b]) curdeg[b]=lim;
                }
                /* G_bstar := (X - xi)*G_bstar = X*G_bstar + xi*G_bstar (char2) */
                {
                    int newlim = curdeg[bstar]+1;
                    if(newlim>MAXDEG) newlim=MAXDEG;
                    for(int b2=0;b2<=l;b2++){
                        for(int a=newlim;a>=1;a--) G(bstar,b2,a) = G(bstar,b2,a-1) ^ gf_mul(xi,G(bstar,b2,a));
                        G(bstar,b2,0) = gf_mul(xi,G(bstar,b2,0));
                    }
                    curdeg[bstar]=newlim;
                }
            }
        }
    }
    return l;
}

/* pick the generator with minimum weighted degree; copy into Qc[a][b] layout matching gs_rs.c */
gf Qc[MAXDEG+1][MAXL+1];
int extract_min_degree_Q(int l){
    int best=-1, bestw=1<<30;
    for(int b=0;b<=l;b++){ int w=wdeg(b,l); if(w<0) continue; if(w<bestw){bestw=w;best=b;} }
    memset(Qc,0,sizeof(Qc));
    int lim=curdeg[best];
    for(int b2=0;b2<=l;b2++) for(int a=0;a<=lim;a++) Qc[a][b2]=G(best,b2,a);
    return best;
}

/* ---- root finding (same 2-level Roth-Ruckenstein as gs_rs.c) ---- */
static int find_roots(gf *coeffs,int deg,gf *roots){
    int allzero=1; for(int i=0;i<=deg;i++) if(coeffs[i]) allzero=0;
    if(allzero) return -1;
    int cnt=0;
    for(int v=0; v<QFIELD; v++){
        gf acc=0,p=1;
        for(int i=0;i<=deg;i++){ acc^=gf_mul(coeffs[i],p); p=gf_mul(p,(gf)v); }
        if(acc==0) roots[cnt++]=(gf)v;
    }
    return cnt;
}
typedef struct { gf f0,f1; } candidate_t;
#define MAXCAND 256
candidate_t cands[MAXCAND]; int ncands;
void root_find(int L){
    gf q0[MAXL+1]; for(int b=0;b<=L;b++) q0[b]=Qc[0][b];
    gf f0roots[QFIELD]; int nf0=find_roots(q0,L,f0roots);
    if(nf0<0) return;
    for(int r0=0;r0<nf0;r0++){
        gf f0=f0roots[r0];
        static gf R[MAXDEG+MAXL+2][MAXL+1]; memset(R,0,sizeof(R));
        int maxA=0;
        for(int b=0;b<=L;b++) for(int a=0;a<=MAXDEG;a++){
            if(!Qc[a][b]) continue;
            for(int j=0;j<=b;j++){
                if(!binom_mod2(b,j)) continue;
                gf coef=gf_mul(Qc[a][b], gf_pow(f0,b-j));
                R[a+j][j]^=coef;
                if(a+j>maxA) maxA=a+j;
            }
        }
        int m=-1;
        for(int a=0;a<=maxA;a++){ int nz=0; for(int j=0;j<=L;j++) if(R[a][j]) nz=1; if(nz){m=a;break;} }
        if(m<0) continue;
        gf q1[MAXL+1]; for(int j=0;j<=L;j++) q1[j]=R[m][j];
        gf f1roots[QFIELD]; int nf1=find_roots(q1,L,f1roots);
        if(nf1<0) continue;
        for(int r1=0;r1<nf1;r1++) if(ncands<MAXCAND){ cands[ncands].f0=f0; cands[ncands].f1=f1roots[r1]; ncands++; }
    }
}


static int gs_decode(const vec *t, int s, gf msg_out[2], int *agreement_out){
    int D = (int)(sqrt((double)N*(KDIM-1)*s*(s+1))) + 2;
    int l;
    int l_used = koetter_interpolate(N, CY, t->a, D, s, &l);
    extract_min_degree_Q(l_used);
    ncands=0;
    root_find(l_used);
    free_generators(l_used);
    int best=-1, best_count=0; gf bestm[2]={0,0};
    for(int c=0;c<ncands;c++){
        int agree=0;
        for(int i=0;i<N;i++) if((cands[c].f0 ^ gf_mul(cands[c].f1,CY[i]))==t->a[i]) agree++;
        if(agree>best){ best=agree; best_count=1; bestm[0]=cands[c].f0; bestm[1]=cands[c].f1; }
        else if(agree==best) best_count++;
    }
    if(ncands==0 || best_count!=1) return 0;
    msg_out[0]=bestm[0]; msg_out[1]=bestm[1]; *agreement_out=best;
    return 1;
}
int main(int argc, char **argv){
    unsigned seed = argc>1? (unsigned)strtoul(argv[1],NULL,0) : (unsigned)time(NULL);
    N = argc>2? atoi(argv[2]) : 150;
    int wkey = argc>3? atoi(argv[3]) : 3;
    int we   = argc>4? atoi(argv[4]) : 1;
    int s    = argc>5? atoi(argv[5]) : 2;
    rng_state = seed? seed : 1;

    enumerate_curve_points();
    printf("Curve y^64+y=x^5 over GF(4096): genus=126, points=%d (+infinity) -> %s\n\n",
           NPOINTS, (NPOINTS+1==20225)?"maximal curve, matches Hasse-Weil-Serre":"MISMATCH");
    if(N>NPOINTS){ fprintf(stderr,"N too large\n"); return 1; }
    for(int i=0;i<N;i++) CY[i]=PY[i];

    vec x=vnew(), ykey=vnew(), h=vnew(), s_=vnew(), r1=vnew(), r2=vnew(), e=vnew();
    vec hy=vnew(), hr2=vnew(), xr2=vnew(), yr1=vnew(), sr2=vnew(), u=vnew(), v=vnew(), uy=vnew(), t=vnew(), E=vnew(), tmp=vnew(), C=vnew();

    sparse(&x,wkey); sparse(&ykey,wkey); sparse(&h,15);
    vmul(&hy,&h,&ykey); vadd(&s_,&x,&hy);
    sparse(&r1,wkey); sparse(&e,we);

    gf r2a=rndgf(), r2b=rndgf();
    vzero(&r2); r2.a[0]=r2a; r2.a[1]=r2b;
    gf message[KDIM]={r2a,r2b};
    cab_encode(&C,message);

    vmul(&hr2,&h,&r2); vadd(&u,&r1,&hr2);
    vmul(&sr2,&s_,&r2); vadd(&tmp,&C,&sr2); vadd(&v,&tmp,&e);
    vmul(&uy,&u,&ykey); vadd(&t,&v,&uy);
    vmul(&xr2,&x,&r2); vmul(&yr1,&ykey,&r1); vadd(&E,&xr2,&yr1); vadd(&E,&E,&e);

    printf("========== PARAMETERS ==========\n");
    printf("code length N=%d (subset of curve's %d points), k=%d, wx=wykey=wr1=%d, we=%d, GS multiplicity s=%d\n\n",
        N,NPOINTS,KDIM,wkey,we,s);

    printf("========== PLAINTEXT ==========\nr2 = (%03x,%03x)\n\n", r2a,r2b);
    printf("========== PUBLIC KEY ==========\n"); print_vec_brief("h",&h); print_vec_brief("s",&s_); printf("\n");
    printf("========== SECRET KEY ==========\n"); print_vec_brief("x",&x); print_vec_brief("ykey",&ykey); printf("\n");
    printf("========== CIPHERTEXT c=(u,v) ==========\n"); print_vec_brief("u",&u); print_vec_brief("v",&v); printf("\n");

    vadd(&tmp,&C,&E);
    int identity_ok = (memcmp(tmp.a,t.a,sizeof(gf)*N)==0);
    printf("identity check  t = C(r2) + E : %s\n", identity_ok?"PASS":"FAIL");
    printf("residual weight(E) = %d / %d\n", weightv(&E), N);
    if(getenv("DUMP_E")){
        printf("E nonzero positions/values:\n");
        for(int i=0;i<N;i++) if(E.a[i]) printf("  E[%d] = %03x\n", i, E.a[i]);
    }
    printf("\n");
    if(!identity_ok) return 1;

    gf msg_rec[2]; int agreement=0;
    int ok = gs_decode(&t, s, msg_rec, &agreement);

    printf("========== GURUSWAMI-SUDAN DECRYPTION RESULT ==========\n");
    printf("original  r2 = (%03x,%03x)\n", r2a,r2b);
    if(ok) printf("recovered r2 = (%03x,%03x)  (agreement=%d/%d)\n", msg_rec[0],msg_rec[1],agreement,N);
    else printf("recovered r2 = (not uniquely recovered by GS at this s)\n");
    int match = ok && msg_rec[0]==r2a && msg_rec[1]==r2b;
    printf("match: %s\n", match?"PASS":"FAIL");
    return match?0:1;
}
