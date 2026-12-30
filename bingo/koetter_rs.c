/* General-k RS Guruswami-Sudan decoder using Koetter interpolation and
 * Roth-Ruckenstein root finding over GF(2^15).
 * Build: cc -O3 -std=c11 -Wall -Wextra koetter_rs.c -lm -o koetter_rs
 * Run:   ./koetter_rs seed n k multiplicity errors
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>

#define Q 32768u
#define MASK 0x7fffu
#define RED 0x8003u             /* x^15 + x + 1, irreducible over GF(2) */
typedef uint16_t gf;
static gf mul(gf a,gf b){ uint32_t x=a,y=b,r=0; for(int i=0;i<15;i++){if(y&1)r^=x;y>>=1;x<<=1;if(x&0x8000u)x^=RED;} return (gf)(r&MASK); }
static gf pw(gf a,unsigned e){gf r=1;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;}
static int odd_binom(int n,int j){return j>=0&&j<=n&&((n&j)==j);}
static uint32_t rng_state=1;
static uint32_t rnd32(void){uint32_t x=rng_state;x^=x<<13;x^=x>>17;x^=x<<5;return rng_state=x;}

/* Dense basis: B[b][y][x], with runtime dimensions. */
typedef struct {int l, dx, stride; gf *v; int *deg;} Basis;
#define AT(B,b,y,x) ((B)->v[((size_t)(b)*(B)->l+(b?0:0))])
static inline gf *cell(Basis *b,int bi,int yi,int xi){return &b->v[((size_t)bi*(b->l+1)+yi)*(b->dx+1)+xi];}
static int weighted_degree(Basis *b,int bi,int k){int best=-1;for(int y=0;y<=b->l;y++)for(int x=0;x<=b->deg[bi];x++)if(*cell(b,bi,y,x)){int w=x+(k-1)*y;if(w>best)best=w;}return best;}
static gf discrepancy(Basis *b,int bi,int alpha,int beta,gf yi,const gf *xp){gf z=0;for(int y=beta;y<=b->l;y++)if(odd_binom(y,beta)){gf t=0;for(int x=alpha;x<=b->deg[bi];x++)if(odd_binom(x,alpha)){gf c=*cell(b,bi,y,x);if(c)t^=mul(c,xp[x-alpha]);}if(t)z^=mul(t,pw(yi,(unsigned)(y-beta)));}return z;}
static int interpolate(int n,const gf *X,const gf *Y,int k,int s,int D,Basis *b){
 int l=D/(k-1); if(l<1)l=1; if(l>64){fprintf(stderr,"Y-degree %d exceeds implementation limit 64\n",l);return 0;}
 b->l=l;b->dx=n*s*(s+1)/2+D+2;b->stride=b->dx+1;b->v=calloc((size_t)(l+1)*(l+1)*(size_t)(b->dx+1),sizeof(gf));b->deg=calloc(l+1,sizeof(int));if(!b->v||!b->deg)return 0;
 for(int i=0;i<=l;i++)*cell(b,i,i,0)=1;
 gf *xp=malloc((size_t)(b->dx+1)*sizeof(gf));gf *delta=malloc((size_t)(l+1)*sizeof(gf));if(!xp||!delta)return 0;
 for(int p=0;p<n;p++){
  xp[0]=1;for(int a=1;a<=b->dx;a++)xp[a]=mul(xp[a-1],X[p]);
  for(int m=0;m<s;m++)for(int nu=0;nu<=m;nu++){
   int al=m-nu,be=nu,star=-1,bw=0;
   for(int i=0;i<=l;i++){delta[i]=discrepancy(b,i,al,be,Y[p],xp);if(delta[i]){int w=weighted_degree(b,i,k);if(star<0||w<bw){star=i;bw=w;}}}
   if(star<0) continue;
   gf ds=delta[star];
   for(int i=0;i<=l;i++)if(i!=star&&delta[i]){gf di=delta[i];int lim=b->deg[i]>b->deg[star]?b->deg[i]:b->deg[star];for(int y=0;y<=l;y++)for(int x=0;x<=lim;x++)*cell(b,i,y,x)=mul(ds,*cell(b,i,y,x))^mul(di,*cell(b,star,y,x));b->deg[i]=lim;}
   int old=b->deg[star];if(old+1>b->dx){free(xp);free(delta);return 0;}
   for(int y=0;y<=l;y++){for(int x=old+1;x>=1;x--)*cell(b,star,y,x)=*cell(b,star,y,x-1)^mul(X[p],*cell(b,star,y,x));*cell(b,star,y,0)=mul(X[p],*cell(b,star,y,0));}b->deg[star]=old+1;
  }
 }
 free(xp);free(delta);return 1;
}

typedef struct {int dx,dy;gf *c;} Poly;
static gf *pc(Poly *p,int x,int y){return &p->c[(size_t)y*(p->dx+1)+x];}
static void poly_free(Poly *p){free(p->c);p->c=NULL;}
static int roots_at_zero(const Poly *p,gf *roots){int nz=0;for(int y=0;y<=p->dy;y++)if(p->c[(size_t)y*(p->dx+1)])nz=1;if(!nz)return -1;int nr=0;for(unsigned v=0;v<Q;v++){gf z=0,yp=1;for(int y=0;y<=p->dy;y++){z^=mul(p->c[(size_t)y*(p->dx+1)],yp);yp=mul(yp,(gf)v);}if(!z)roots[nr++]=(gf)v;}return nr;}
static int verify_candidate(const gf *f,int k,const gf *X,const gf *Y,int n,int *agree){int a=0;for(int i=0;i<n;i++){gf z=0,xp=1;for(int j=0;j<k;j++){z^=mul(f[j],xp);xp=mul(xp,X[i]);}if(z==Y[i])a++;}*agree=a;return 1;}
static int found=0, candidates=0, max_candidates=10000;static gf *answer,*work;static int N,K,NEED;static const gf *XX,*YY;
/* RR recursion: Q(X, X*Y+c), remove the largest common X power. */
static void rr(Poly *p,int depth){
 if(found||candidates>=max_candidates)return;
 if(depth==K){int ag=0;verify_candidate(work,K,XX,YY,N,&ag);candidates++;if(ag>=NEED){memcpy(answer,work,(size_t)K*sizeof(gf));found=1;}return;}
 gf *roots=malloc(Q*sizeof(gf));if(!roots)return;int nr=roots_at_zero(p,roots);if(nr<=0){free(roots);return;}
 for(int ri=0;ri<nr&&!found&&candidates<max_candidates;ri++){
  gf c=roots[ri];Poly t={p->dx+p->dy,p->dy,NULL};size_t sz=(size_t)(t.dx+1)*(t.dy+1);t.c=calloc(sz,sizeof(gf));if(!t.c)break;
  for(int y=0;y<=p->dy;y++)for(int x=0;x<=p->dx;x++){gf a=*pc(p,x,y);if(!a)continue;for(int j=0;j<=y;j++)if(odd_binom(y,j)){gf cc=mul(a,pw(c,(unsigned)(y-j)));*pc(&t,x+j,j)^=cc;}}
  int minx=t.dx+1;for(int x=0;x<=t.dx;x++){int nz=0;for(int y=0;y<=t.dy;y++)if(*pc(&t,x,y)){nz=1;break;}if(nz){minx=x;break;}}
  if(minx<=t.dx){Poly u={t.dx-minx,t.dy,NULL};u.c=calloc((size_t)(u.dx+1)*(u.dy+1),sizeof(gf));if(u.c){for(int y=0;y<=u.dy;y++)for(int x=0;x<=u.dx;x++)*pc(&u,x,y)=*pc(&t,x+minx,y);work[depth]=c;rr(&u,depth+1);poly_free(&u);}}
  poly_free(&t);
 }
 free(roots);
}
int main(int argc,char **argv){
 rng_state=argc>1?(uint32_t)strtoul(argv[1],0,0):1;if(!rng_state)rng_state=1;
 int n=argc>2?atoi(argv[2]):20000,k=argc>3?atoi(argv[3]):1000,s=argc>4?atoi(argv[4]):2,errors=argc>5?atoi(argv[5]):5000;
 if(n<2||k<1||k>=n||n>=(int)Q||s<1||s>12||errors<0||errors>=n){fprintf(stderr,"usage: %s seed n k multiplicity errors (2<=n<32768, 1<=k<n, 1<=s<=12)\n",argv[0]);return 2;}
 gf *X=malloc((size_t)n*sizeof(gf)),*Y=malloc((size_t)n*sizeof(gf)),*R=malloc((size_t)n*sizeof(gf)),*f=malloc((size_t)k*sizeof(gf)),*out=calloc((size_t)k,sizeof(gf));int *used=calloc((size_t)n,sizeof(int));if(!X||!Y||!R||!f||!out||!used)return 2;
 for(int i=0;i<n;i++) X[i]=(gf)i;
 for(int j=0;j<k;j++) f[j]=(gf)(rnd32()&MASK);
 for(int i=0;i<n;i++){gf z=0,xp=1;for(int j=0;j<k;j++){z^=mul(f[j],xp);xp=mul(xp,X[i]);}Y[i]=R[i]=z;}
 for(int e=0;e<errors;e++){int p;do{p=(int)(rnd32()%(uint32_t)n);}while(used[p]);used[p]=1;gf v;do{v=(gf)(rnd32()&MASK);}while(v==R[p]);R[p]=v;}
 double target=sqrt((double)n*(k-1)*s*(s+1));int D=(int)ceil(target)+1;Basis b={0};printf("GF(2^15) n=%d k=%d multiplicity=%d errors=%d D=%d\n",n,k,s,errors,D);fflush(stdout);
 clock_t t0=clock();if(!interpolate(n,X,R,k,s,D,&b)){fprintf(stderr,"interpolation failed (memory/degree limit)\n");return 1;}int best=-1,bw=0;for(int i=0;i<=b.l;i++){int w=weighted_degree(&b,i,k);if(w>=0&&(best<0||w<bw)){best=i;bw=w;}}
 Poly q={b.deg[best],b.l,NULL};q.c=calloc((size_t)(q.dx+1)*(q.dy+1),sizeof(gf));if(!q.c)return 1;for(int y=0;y<=q.dy;y++)for(int x=0;x<=q.dx;x++)*pc(&q,x,y)=*cell(&b,best,y,x);
 printf("interpolation: %.3f s, Y-degree=%d, selected weighted degree=%d\n",(double)(clock()-t0)/CLOCKS_PER_SEC,b.l,bw);fflush(stdout);
 N=n;K=k;NEED=n-errors;XX=X;YY=R;answer=out;work=calloc((size_t)k,sizeof(gf));rr(&q,0);
 int ag=0;verify_candidate(out,k,X,R,n,&ag);printf("RR candidates tested=%d (cap=%d)\n",candidates,max_candidates);printf("recovered=%s, agreement=%d/%d, required=%d\n",found?"YES":"NO",ag,n,NEED);
 printf("original message coefficients (hex):");for(int j=0;j<k;j++)printf(" %04x",f[j]);printf("\n");if(found){printf("recovered coefficients (hex):");for(int j=0;j<k;j++)printf(" %04x",out[j]);printf("\n");printf("message_equal=%s\n",memcmp(f,out,(size_t)k*sizeof(gf))==0?"YES":"NO");}
 poly_free(&q);free(b.v);free(b.deg);free(work);free(X);free(Y);free(R);free(f);free(out);free(used);return found?0:3;
}
