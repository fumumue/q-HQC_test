/*
 * rs_gao_prime.c -- Gao decoder for evaluation RS codes over a prime field F_p.
 *
 * This is the first independent prime-field component for the HQC_Prime branch.
 * Evaluation points are 0,1,...,n-1 in F_p; therefore n <= p.
 *
 * Build: cc -O3 -std=c11 -Wall -Wextra -Wpedantic rs_gao_prime.c -o rs_gao_prime
 * Run:   ./rs_gao_prime --p 10007 --len 1000 --k 200 --errors 400 --seed 1
 *
 * Gao decoding is unique decoding: errors <= floor((n-k)/2).
 * Experimental code only; xorshift is not a cryptographic RNG.
 */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint32_t F;
static F P;
static uint32_t rng_state = 1;

static uint32_t rnd32(void) {
    uint32_t x = rng_state;
    x ^= x << 13; x ^= x >> 17; x ^= x << 5;
    return rng_state = x;
}
static inline F add(F a, F b) { uint64_t z=(uint64_t)a+b; return (F)(z>=P?z-P:z); }
static inline F sub(F a, F b) { return a>=b?a-b:(F)((uint64_t)a+P-b); }
static inline F mul(F a, F b) { return (F)((uint64_t)a*b%P); }
static F power(F a, uint64_t e) {
    F r=1;
    while(e) { if(e&1) r=mul(r,a); a=mul(a,a); e>>=1; }
    return r;
}
static F inv(F a) { return a ? power(a,P-2) : 0; }

typedef struct { int d; F *c; } Poly;
static Poly poly_new(int d) {
    Poly a={d,calloc((size_t)d+1,sizeof(F))};
    return a;
}
static void poly_free(Poly *a) { free(a->c); a->c=NULL; a->d=-1; }
static void trim(Poly *a) { while(a->d>0 && !a->c[a->d]) --a->d; }
static Poly poly_mul_linear(const Poly *a,F root) {
    Poly b=poly_new(a->d+1);
    if(!b.c) return (Poly){-1,NULL};
    for(int i=0;i<=a->d;i++) {
        b.c[i]=sub(b.c[i],mul(a->c[i],root));
        b.c[i+1]=add(b.c[i+1],a->c[i]);
    }
    trim(&b); return b;
}
static Poly interpolate(int n,const F *x,const F *y) {
    F *dd=malloc((size_t)n*sizeof(F));
    if(!dd) return (Poly){-1,NULL};
    memcpy(dd,y,(size_t)n*sizeof(F));
    for(int j=1;j<n;j++)
        for(int i=n-1;i>=j;i--)
            dd[i]=mul(sub(dd[i],dd[i-1]),inv(sub(x[i],x[i-j])));
    Poly r=poly_new(n-1),b=poly_new(0);
    if(!r.c||!b.c) { free(dd);poly_free(&r);poly_free(&b);return (Poly){-1,NULL}; }
    r.c[0]=dd[0]; b.c[0]=1;
    for(int i=1;i<n;i++) {
        Poly nb=poly_mul_linear(&b,x[i-1]);
        if(!nb.c) { free(dd);poly_free(&r);poly_free(&b);return (Poly){-1,NULL}; }
        poly_free(&b);b=nb;
        for(int j=0;j<=b.d;j++) r.c[j]=add(r.c[j],mul(dd[i],b.c[j]));
    }
    trim(&r);poly_free(&b);free(dd);return r;
}
static Poly vanishing_poly(int n,const F *x) {
    Poly g=poly_new(0); if(!g.c)return (Poly){-1,NULL};g.c[0]=1;
    for(int i=0;i<n;i++) {
        Poly h=poly_mul_linear(&g,x[i]);
        if(!h.c){poly_free(&g);return (Poly){-1,NULL};}
        poly_free(&g);g=h;
    }
    return g;
}
/* Return a mod b; optionally return quotient. */
static Poly divrem(const Poly *a,const Poly *b,Poly *qout) {
    if(!b->c|| (b->d==0&&!b->c[0]))return (Poly){-1,NULL};
    Poly r=poly_new(a->d),q=poly_new(a->d>=b->d?a->d-b->d:0);
    if(!r.c||!q.c){poly_free(&r);poly_free(&q);return (Poly){-1,NULL};}
    memcpy(r.c,a->c,((size_t)a->d+1)*sizeof(F));trim(&r);
    F il=inv(b->c[b->d]);
    while(r.d>=b->d && !(r.d==0&&!r.c[0])) {
        int s=r.d-b->d;F z=mul(r.c[r.d],il);q.c[s]=add(q.c[s],z);
        for(int j=0;j<=b->d;j++)r.c[j+s]=sub(r.c[j+s],mul(z,b->c[j]));
        trim(&r);
    }
    trim(&q);
    if(qout)*qout=q;else poly_free(&q);
    return r;
}
static Poly add_product(const Poly *a,const Poly *q,const Poly *b) {
    int d=a->d;if(q->d+b->d>d)d=q->d+b->d;
    Poly z=poly_new(d);if(!z.c)return (Poly){-1,NULL};
    for(int i=0;i<=a->d;i++)z.c[i]=a->c[i];
    for(int i=0;i<=q->d;i++)for(int j=0;j<=b->d;j++)
        z.c[i+j]=sub(z.c[i+j],mul(q->c[i],b->c[j]));
    trim(&z);return z;
}
static int exact_div(const Poly *a,const Poly *b,Poly *out) {
    Poly q={-1,NULL};Poly r=divrem(a,b,&q);
    if(!r.c)return 0;
    int ok=r.d==0&&r.c[0]==0;poly_free(&r);
    if(!ok){poly_free(&q);return 0;}*out=q;return 1;
}
static F eval(const Poly *a,F x) {
    F z=0;for(int i=a->d;i>=0;i--)z=add(mul(z,x),a->c[i]);return z;
}
static int is_prime(uint32_t n) {
    if (n < 2) return 0;
    if ((n & 1u) == 0) return n == 2;
    for (uint32_t d = 3; (uint64_t)d * d <= n; d += 2)
        if (n % d == 0) return 0;
    return 1;
}
static int parse_u32(const char *s, uint32_t *v) {
    char *e = NULL;
    errno = 0;
    unsigned long z = strtoul(s, &e, 0);
    if (errno || !s[0] || !e || *e || z > UINT32_MAX) return 0;
    *v = (uint32_t)z;
    return 1;
}
static void usage(const char *p) {
    printf("Usage: %s --p PRIME --len N --k K --errors E [--seed S]\n"
           "  PRIME: prime <= 65521; evaluation points are 0,...,N-1 (N<=p)\n"
           "  Gao unique-decoding condition: E <= floor((N-K)/2)\n",p);
}
int main(int argc,char **argv) {
    uint32_t p=10007,seed=1,tmp;int n=1000,k=200,e=400;
    for(int i=1;i<argc;i++) {
        if(!strcmp(argv[i],"--help")||!strcmp(argv[i],"-h")){usage(argv[0]);return 0;}
        if(i+1>=argc){fprintf(stderr,"missing value for %s\n",argv[i]);return 2;}
        const char *o=argv[i++];
        if(!parse_u32(argv[i],&tmp)){fprintf(stderr,"invalid value: %s\n",argv[i]);return 2;}
        if(!strcmp(o,"--p"))p=tmp;
        else if(!strcmp(o,"--len")){if(tmp>INT_MAX)return 2;n=(int)tmp;}
        else if(!strcmp(o,"--k")){if(tmp>INT_MAX)return 2;k=(int)tmp;}
        else if(!strcmp(o,"--errors")){if(tmp>INT_MAX)return 2;e=(int)tmp;}
        else if(!strcmp(o,"--seed"))seed=tmp;
        else {fprintf(stderr,"unknown option: %s\n",o);usage(argv[0]);return 2;}
    }
    if(p>65521||!is_prime(p)||n<2||(uint32_t)n>p||k<1||k>=n||e<0||e>(n-k)/2) {
        fprintf(stderr,"require prime 2<=p<=65521, 2<=N<=p, 1<=k<N, 0<=errors<=floor((N-k)/2)\n");
        return 2;
    }
    P=p;rng_state=seed?seed:1;
    F *x=malloc((size_t)n*sizeof(F)),*y=malloc((size_t)n*sizeof(F)),*msg=malloc((size_t)k*sizeof(F));
    unsigned char *used=calloc((size_t)n,1);
    if(!x||!y||!msg||!used){fprintf(stderr,"allocation failed\n");return 1;}
    for(int i=0;i<n;i++)x[i]=(F)i;
    for(int j=0;j<k;j++)msg[j]=rnd32()%P;
    for(int i=0;i<n;i++){F z=0;for(int j=k-1;j>=0;j--)z=add(mul(z,x[i]),msg[j]);y[i]=z;}
    for(int z=0;z<e;z++){int at;do{at=(int)(rnd32()%(uint32_t)n);}while(used[at]);used[at]=1;F v;do{v=rnd32()%P;}while(v==y[at]);y[at]=v;}
    printf("Prime-field RS/Gao: F_%u N=%d k=%d errors=%d radius=%d seed=%u\n",p,n,k,e,(n-k)/2,seed);
    clock_t t=clock();Poly R=interpolate(n,x,y),G=vanishing_poly(n,x);
    if(!R.c||!G.c){fprintf(stderr,"interpolation allocation failed\n");return 1;}
    printf("interpolation + G(X): %.3fs\n",(double)(clock()-t)/CLOCKS_PER_SEC);
    Poly r0=G,r1=R,t0=poly_new(0),t1=poly_new(0);G.c=NULL;R.c=NULL;
    if(!t0.c||!t1.c){fprintf(stderr,"allocation failed\n");return 1;}t1.c[0]=1;
    int bound=(n+k)/2;t=clock();
    while(r1.d>bound && !(r1.d==0&&!r1.c[0])) {
        Poly q={-1,NULL},r2=divrem(&r0,&r1,&q);
        if(!r2.c||!q.c){fprintf(stderr,"Euclidean division failed\n");return 1;}
        Poly t2=add_product(&t0,&q,&t1);
        poly_free(&r0);r0=r1;r1=r2;poly_free(&t0);t0=t1;t1=t2;poly_free(&q);
        if(!t1.c){fprintf(stderr,"Euclidean allocation failed\n");return 1;}
    }
    printf("Euclidean phase: %.3fs (deg r=%d, deg locator=%d)\n",(double)(clock()-t)/CLOCKS_PER_SEC,r1.d,t1.d);
    Poly f={-1,NULL};
    int ok=t1.c&&t1.d<=(n-k)/2&&exact_div(&r1,&t1,&f)&&f.d<k;
    int agree=0;if(ok)for(int i=0;i<n;i++)if(eval(&f,x[i])==y[i])agree++;
    int equal=ok&&f.d<k;
    if(equal)for(int i=0;i<k;i++)if((i<=f.d?f.c[i]:0)!=msg[i])equal=0;
    printf("agreement=%d/%d; decode=%s; message_equal=%s\n",agree,n,ok&&agree>=n-e?"SUCCESS":"FAIL",equal?"YES":"NO");
    printf("message (original):");for(int i=0;i<k;i++)printf(" %u",msg[i]);puts("");
    if(ok){printf("message (recovered):");for(int i=0;i<k;i++)printf(" %u",i<=f.d?f.c[i]:0);puts("");}
    poly_free(&r0);poly_free(&r1);poly_free(&t0);poly_free(&t1);if(f.c)poly_free(&f);
    free(x);free(y);free(msg);free(used);
    return ok&&agree>=n-e&&equal?0:3;
}
