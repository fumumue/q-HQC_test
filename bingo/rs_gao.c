/* Gao decoder for evaluation RS codes over GF(2^15).
 * Build: cc -O3 -march=native -std=c11 -Wall -Wextra rs_gao.c -o rs_gao
 * Run:   ./rs_gao [seed [n [k [errors]]]]
 * Field: GF(2^15), primitive polynomial x^15+x+1 (0x8003).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define Q 32768
#define ORDER 32767
#define RED 0x8003u
#define MASK 0x7fffu
static uint16_t expt[2*ORDER], logt[Q];
static uint32_t state=1;
static uint32_t rnd32(void){uint32_t x=state;x^=x<<13;x^=x>>17;x^=x<<5;return state=x;}
static void field_init(void){uint32_t x=1;for(int i=0;i<ORDER;i++){expt[i]=(uint16_t)x;logt[x]=(uint16_t)i;x<<=1;if(x&0x8000u)x^=RED;x&=MASK;}for(int i=ORDER;i<2*ORDER;i++)expt[i]=expt[i-ORDER];}
static inline uint16_t gm(uint16_t a,uint16_t b){if(!a||!b)return 0;return expt[logt[a]+logt[b]];}
static inline uint16_t gi(uint16_t a){return a?expt[ORDER-logt[a]]:0;}
static inline uint16_t gd(uint16_t a,uint16_t b){return a?gm(a,gi(b)):0;}
typedef struct {int d;uint16_t *c;} Poly;
static Poly allocp(int d){Poly p={d,calloc((size_t)d+1,sizeof(uint16_t))};return p;}
static void trim(Poly *p){while(p->d>0&&!p->c[p->d])p->d--;}
static void frep(Poly *p){free(p->c);p->c=NULL;}
static Poly mul_linear(const Poly *a,uint16_t root){Poly b=allocp(a->d+1);for(int i=0;i<=a->d;i++){b.c[i]^=gm(a->c[i],root);b.c[i+1]^=a->c[i];}trim(&b);return b;}
static Poly interpolate(int n,const uint16_t *x,const uint16_t *y){
 uint16_t *dd=malloc((size_t)n*sizeof(uint16_t));if(!dd)return (Poly){0,NULL};memcpy(dd,y,(size_t)n*sizeof(uint16_t));
 for(int order=1;order<n;order++)for(int j=n-1;j>=order;j--)dd[j]=gd(dd[j]^dd[j-1],x[j]^x[j-order]);
 Poly r=allocp(n-1),basis=allocp(0);r.c[0]=dd[0];basis.c[0]=1;
 for(int i=1;i<n;i++){Poly nb=mul_linear(&basis,x[i-1]);frep(&basis);basis=nb;if(dd[i])for(int j=0;j<=basis.d;j++)r.c[j]^=gm(dd[i],basis.c[j]);}
 trim(&r);frep(&basis);free(dd);return r;
}
static Poly product_points(int n,const uint16_t *x){Poly g=allocp(0);g.c[0]=1;for(int i=0;i<n;i++){Poly h=mul_linear(&g,x[i]);frep(&g);g=h;}return g;}
static Poly rem_poly(const Poly *a,const Poly *b,Poly *quot){
 Poly r=allocp(a->d);memcpy(r.c,a->c,((size_t)a->d+1)*sizeof(uint16_t));trim(&r);
 Poly q=allocp(a->d>=b->d?a->d-b->d:0);
 if(b->d==0&&!b->c[0]){frep(&r);frep(&q);return (Poly){0,NULL};}
 uint16_t inv=gi(b->c[b->d]);
 while(r.d>=b->d && !(r.d==0&&r.c[0]==0)){
  int sh=r.d-b->d;uint16_t z=gm(r.c[r.d],inv);q.c[sh]^=z;
  for(int j=0;j<=b->d;j++) r.c[j+sh]^=gm(z,b->c[j]);
  trim(&r);
 }
 trim(&q);if(quot)*quot=q;else frep(&q);return r;
}
static Poly addmul(const Poly *a,const Poly *q,const Poly *b){int zd=a->d; if(q->d+b->d>zd) zd=q->d+b->d; Poly z=allocp(zd);memcpy(z.c,a->c,((size_t)a->d+1)*sizeof(uint16_t));for(int i=0;i<=q->d;i++)if(q->c[i])for(int j=0;j<=b->d;j++)z.c[i+j]^=gm(q->c[i],b->c[j]);trim(&z);return z;}
static int divide_exact(const Poly *a,const Poly *b,Poly *out){Poly q;Poly r=rem_poly(a,b,&q);int ok=(r.d==0&&r.c[0]==0);frep(&r);if(!ok){frep(&q);return 0;}*out=q;return 1;}
static uint16_t eval(const Poly *p,uint16_t x){uint16_t z=0;for(int i=p->d;i>=0;i--)z=gm(z,x)^p->c[i];return z;}
int main(int argc,char **argv){
 state=argc>1?(uint32_t)strtoul(argv[1],0,0):1;if(!state)state=1;
 int n=argc>2?atoi(argv[2]):20000,k=argc>3?atoi(argv[3]):1000,errors=argc>4?atoi(argv[4]):5000;
 if(n<2||n>=Q||k<1||k>=n||errors<0||errors>=(n-k+1)/2){fprintf(stderr,"usage: %s [seed [n [k [errors]]]], require 2<=n<32768, 1<=k<n, errors<=floor((n-k)/2)\n",argv[0]);return 2;}
 field_init();uint16_t *x=malloc((size_t)n*sizeof(uint16_t)),*y=malloc((size_t)n*sizeof(uint16_t)),*f=malloc((size_t)k*sizeof(uint16_t));unsigned char *used=calloc((size_t)n,1);if(!x||!y||!f||!used)return 2;
 for(int i=0;i<n;i++)x[i]=(uint16_t)i;
 for(int j=0;j<k;j++)f[j]=(uint16_t)(rnd32()&MASK);
 for(int i=0;i<n;i++){uint16_t z=0;for(int j=k-1;j>=0;j--)z=gm(z,x[i])^f[j];y[i]=z;}
 for(int e=0;e<errors;e++){int p;do{p=(int)(rnd32()%(uint32_t)n);}while(used[p]);used[p]=1;uint16_t z;do{z=(uint16_t)(rnd32()&MASK);}while(z==y[p]);y[p]=z;}
 printf("Gao RS decoder: GF(2^15), n=%d, k=%d, errors=%d, unique-decoding radius=%d\n",n,k,errors,(n-k)/2);fflush(stdout);
 clock_t t0=clock();Poly R=interpolate(n,x,y),G=product_points(n,x);if(!R.c||!G.c){fprintf(stderr,"allocation failed\n");return 1;}
 printf("interpolation + G(X): %.3f s (deg R=%d, deg G=%d)\n",(double)(clock()-t0)/CLOCKS_PER_SEC,R.d,G.d);fflush(stdout);
 Poly r0=G,r1=R,t0p=allocp(0),t1p=allocp(0);G.c=NULL;R.c=NULL;t1p.c[0]=1;int bound=(n+k-1)/2;
 t0=clock();while(r1.d>bound && !(r1.d==0&&r1.c[0]==0)){Poly q={0,NULL};Poly r2=rem_poly(&r0,&r1,&q);Poly t2=addmul(&t0p,&q,&t1p);frep(&r0);r0=r1;r1=r2;frep(&t0p);t0p=t1p;t1p=t2;frep(&q);}
 printf("Euclidean decoding: %.3f s (deg remainder=%d, deg locator=%d)\n",(double)(clock()-t0)/CLOCKS_PER_SEC,r1.d,t1p.d);fflush(stdout);
 Poly msg={0,NULL};int ok=(t1p.d<=(n-k)/2)&&divide_exact(&r1,&t1p,&msg)&&msg.d<k;
 int agree=0;if(ok)for(int i=0;i<n;i++)if(eval(&msg,x[i])==y[i])agree++;
 printf("decode=%s, agreement=%d/%d, required=%d\n",ok&&agree>=n-errors?"SUCCESS":"FAIL",agree,n,n-errors);
 printf("original message:");for(int i=0;i<k;i++)printf(" %04x",f[i]);printf("\n");
 if(ok){printf("recovered message:");for(int i=0;i<k;i++)printf(" %04x",i<=msg.d?msg.c[i]:0);printf("\n");printf("message_equal=%s\n",msg.d<k&&memcmp(f,msg.c,(size_t)k*sizeof(uint16_t))==0?"YES":"NO");}
 frep(&R);frep(&G);frep(&r0);frep(&r1);frep(&t0p);frep(&t1p);if(msg.c)frep(&msg);free(x);free(y);free(f);free(used);return ok&&agree>=n-errors?0:3;
}
