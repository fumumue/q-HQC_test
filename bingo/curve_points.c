/* Enumerate affine points of y^64+y=x^5 over GF(4096). 
   L(y)=y^64+y is GF(2)-linear; build its 12x12 matrix, find kernel + solve L(y)=c. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define Q 4096
#define MASK 0x0fff
#define RED 0x1053
typedef uint16_t gf;

static gf gf_mul(gf a,gf b){ uint32_t aa=a,bb=b,r=0; for(int i=0;i<12;i++){ if(bb&1u) r^=aa; bb>>=1; aa<<=1; if(aa&0x1000u) aa^=RED; } return (gf)(r&MASK); }
static gf gf_pow(gf a,unsigned e){ gf r=1; while(e){ if(e&1u) r=gf_mul(r,a); a=gf_mul(a,a); e>>=1; } return r; }

/* L(y) = y^64 + y, as GF(2)-linear map on 12-bit vectors */
static gf L(gf y){ return gf_pow(y,64) ^ y; }

/* build matrix M[12] where M[i] = L(2^i) (column i, as a 12-bit value) */
gf M[12];
void build_matrix(void){ for(int i=0;i<12;i++) M[i]=L((gf)(1u<<i)); }

/* Gaussian elimination to solve L(y)=c. Returns 1 if solvable (sets y0, and kernel basis
   kbasis[kdim] with kdim = nullity), else 0. */
int kdim_global=-1;
gf kbasis[12];

int solve_L(gf c, gf *y0){
    /* augmented matrix: 12 equations (one per output bit), 12 unknowns (input bits),
       representing the linear map as columns M[0..11], solve M*v = c (c as 12-bit target) */
    /* We do elimination on columns (since M[i] gives L(e_i) as a combination of output bits).
       Represent system as: for unknown vector v=(v0..v11), output = XOR_i (v_i * M[i]).
       We want this == c. This is solving a linear system over GF(2)^12.
       Use standard Gaussian elimination: build 12x13 augmented matrix where row r = bit r of
       (M[0],M[1],...,M[11], c) transposed appropriately. Simpler: treat M[i] as COLUMN vectors
       of a 12x12 matrix A (bit r of M[i] = A[r][i]), solve A v = c. */
    int A[12][13];
    for(int r=0;r<12;r++){
        for(int cidx=0;cidx<12;cidx++) A[r][cidx] = (M[cidx]>>r)&1;
        A[r][12] = (c>>r)&1;
    }
    int pivcol[12]; for(int i=0;i<12;i++) pivcol[i]=-1;
    int row=0;
    for(int col=0; col<12 && row<12; col++){
        int piv=-1;
        for(int r=row;r<12;r++) if(A[r][col]){ piv=r; break; }
        if(piv<0) continue;
        if(piv!=row){ for(int cc=0;cc<13;cc++){ int t=A[row][cc]; A[row][cc]=A[piv][cc]; A[piv][cc]=t; } }
        for(int r=0;r<12;r++){
            if(r!=row && A[r][col]){ for(int cc=0;cc<13;cc++) A[r][cc]^=A[row][cc]; }
        }
        pivcol[row]=col;
        row++;
    }
    int rank=row;
    /* check consistency: any row beyond rank with all-zero lhs but nonzero rhs => inconsistent.
       Since we already reduced, rows row..11 should be all zero in A[r][0..11]; check A[r][12] */
    for(int r=rank;r<12;r++) if(A[r][12]){ return 0; }
    /* build particular solution: free variables = 0, pivot variables = A[r][12] */
    gf y0v=0;
    int is_pivot_col[12]={0};
    for(int r=0;r<rank;r++) is_pivot_col[pivcol[r]]=1;
    for(int r=0;r<rank;r++) if(A[r][12]) y0v |= (1u<<pivcol[r]);
    *y0=y0v;
    /* kernel basis: for each free column f, set v_f=1, others free=0, back-substitute via pivot rows */
    int kd=0;
    for(int f=0; f<12; f++){
        if(is_pivot_col[f]) continue;
        gf kv = (1u<<f);
        for(int r=0;r<rank;r++) if(A[r][f]) kv |= (1u<<pivcol[r]);
        kbasis[kd++]=kv;
    }
    kdim_global=kd;
    return 1;
}

int main(){
    build_matrix();
    /* sanity: verify L via matrix matches direct computation for random values */
    srand(1);
    for(int t=0;t<20;t++){
        gf yv=rand()&MASK;
        gf direct = L(yv);
        gf viaM=0; for(int i=0;i<12;i++) if((yv>>i)&1) viaM ^= M[i];
        if(direct!=viaM){ printf("MATRIX MISMATCH at y=%03x: direct=%03x viaM=%03x\n",yv,direct,viaM); return 1; }
    }
    printf("matrix sanity check: PASS\n");

    gf y0; 
    int solvable_count=0, total_points=0;
    int kd_seen=-1;
    for(int x0=0; x0<Q; x0++){
        gf c = gf_pow((gf)x0,5);
        if(solve_L(c,&y0)){
            solvable_count++;
            kd_seen=kdim_global;
            total_points += (1<<kdim_global);
        }
    }
    printf("solvable x values: %d / %d\n", solvable_count, Q);
    printf("kernel dimension (should be 6, i.e. 64 roots per solvable x) = %d\n", kd_seen);
    printf("total affine points on y^64+y=x^5 = %d  (+1 at infinity = %d)\n", total_points, total_points+1);
    printf("expected (Hasse-Weil-Serre, genus 126): 20225\n");
    return 0;
}
