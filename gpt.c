
#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>

/*
 * Toy polynomial experiment over GF(2).
 *
 * BCH[31,21,5]:
 *   generator g(x) = x^10 + x^9 + x^8 + x^6 + x^5
 *                  + x^3 + 1
 *   represented by 0x769.
 *
 * Polynomial degree is limited to 63.
 */

typedef uint64_t poly;

static int deg(poly a)
{
    if (!a) return -1;
    int d = -1;
    while (a) {
        a >>= 1;
        d++;
    }
    return d;
}

static poly padd(poly a, poly b)
{
    return a ^ b;
}

static poly pmul(poly a, poly b)
{
    poly r = 0;

    while (b) {
        if (b & 1)
            r ^= a;
        b >>= 1;
        a <<= 1;
    }
    return r;
}

/* Polynomial division over GF(2). */
static poly pdiv(poly a, poly b, poly *rem)
{
    if (!b) {
        *rem = 0;
        return 0;
    }

    poly q = 0;
    int db = deg(b);

    while (a && deg(a) >= db) {
        int shift = deg(a) - db;
        q ^= (poly)1 << shift;
        a ^= b << shift;
    }

    *rem = a;
    return q;
}

static poly pmod(poly a, poly b)
{
    poly r;
    pdiv(a, b, &r);
    return r;
}

static void show(const char *name, poly a)
{
    printf("%-12s = 0x%016" PRIx64 "  degree=%d\n",
           name, a, deg(a));
}

static int check(int condition, const char *name)
{
    printf("[%s] %s\n", condition ? "PASS" : "FAIL", name);
    return condition;
}

int main(void)
{
    const int n = 31;
    const int K = 21;

    /* BCH[31,21,5] generator polynomial. */
    const poly g = 0x769;

    /*
     * Toy parameters.
     *
     * deg(h)  = 3
     * deg(y)  = 2
     * deg(x)  = 12
     * deg(r2) = 4
     * deg(r1) = 7
     * deg(f)  = 1
     */

    poly h  = 0xB;
    poly y  = 0x5;
    poly x  = 0x1A35;
    poly r2 = 0x15;
    poly kk = 0x13;
    poly rem = 0x5;
    poly f  = 0x3;

    printf("\n=== Parameters ===\n");

    show("h", h);
    show("y", y);
    show("x", x);
    show("r2", r2);
    show("k", kk);
    show("f", f);

    /* r1 = h*k + remainder */
    poly r1 = padd(pmul(h, kk), rem);

    show("r1", r1);

    /* Public key s = x + h*y */
    poly hy = pmul(h, y);
    poly s = padd(x, hy);

    printf("\n=== Public key ===\n");

    show("h*y", hy);
    show("s", s);

    /* Encryption-related vector u = r1 + h*r2 */
    poly hr2 = pmul(h, r2);
    poly u = padd(r1, hr2);

    printf("\n=== u / h attack ===\n");

    show("h*r2", hr2);
    show("u", u);

    poly division_rem;
    poly quotient = pdiv(u, h, &division_rem);

    show("u/h", quotient);
    show("division rem", division_rem);

    printf("Expected quotient k+r2 = 0x%" PRIx64 "\n",
           kk ^ r2);

    /* Verify degree conditions. */
    printf("\n=== Degree conditions ===\n");

    int ok = 1;

    ok &= check(deg(f) < deg(y) && deg(y) < deg(x),
                "deg(f) < deg(y) < deg(x)");

    ok &= check(deg(r1) == deg(h) + deg(r2),
                "deg(r1) = deg(h) + deg(r2)");

    ok &= check(deg(h) + deg(r2) + deg(y) < deg(x),
                "deg(h)+deg(r2)+deg(y) < deg(x)");

    ok &= check(deg(x) + deg(r2) < n,
                "deg(x)+deg(r2) < n");

    ok &= check(deg(x) + deg(r2) >= n - K,
                "deg(x)+deg(r2) >= n-K");

    ok &= check(deg(h) <= deg(x),
                "deg(h) <= deg(x)");

    ok &= check(division_rem == rem,
                "division remainder is correct");

    ok &= check(quotient == (kk ^ r2),
                "u/h = k+r2");

    /* Recover the quotient-related polynomial. */
    poly fp = padd(f, pmul(s, kk));

    printf("\n=== f' construction ===\n");

    show("f", f);
    show("s*k", pmul(s, kk));
    show("f'", fp);

    /* Demonstrate the upper coefficient leakage. */
    printf("\n=== Upper coefficient leakage ===\n");

    int leak_start = deg(hy) + 1;
    int leak_count = deg(x) - deg(hy);

    printf("deg(h*y) = %d\n", deg(hy));
    printf("deg(x)   = %d\n", deg(x));
    printf("Visible coefficient range: %d .. %d\n",
           leak_start, deg(x));
    printf("Number of guaranteed visible coefficients: %d\n",
           leak_count);

    poly mask = ~(((poly)1 << leak_start) - 1);

    ok &= check((x & mask) == (s & mask),
                "upper coefficients of x and s are identical");

    /* BCH syndrome experiment. */
    printf("\n=== BCH[31,21,5] syndrome experiment ===\n");

    /*
     * A multiple of g is a BCH codeword.
     * Its syndrome (remainder modulo g) is zero.
     */
    poly message = 0x15555;
    poly c = pmul(message, g);

    show("generator", g);
    show("message", message);
    show("codeword c", c);

    poly syndrome1 = pmod(fp, g);
    poly syndrome2 = pmod(padd(fp, c), g);

    show("syndrome 1", syndrome1);
    show("syndrome 2", syndrome2);

    ok &= check(deg(fp) < n && deg(c) < n,
                "both vectors fit in length 31");

    ok &= check(syndrome1 == syndrome2,
                "adding BCH codeword does not change syndrome");

    /*
     * Compare the two possible residues modulo s.
     */
    poly candidate1 = pmod(fp, s);
    poly candidate2 = pmod(padd(fp, c), s);

    printf("\n=== Candidate ambiguity ===\n");

    show("candidate 1", candidate1);
    show("candidate 2", candidate2);

    printf("Original f = 0x%" PRIx64 "\n", f);

    if (candidate1 != candidate2) {
        printf("Different residues: syndrome alone does not\n");
        printf("identify the correct representative.\n");
    } else {
        printf("Same residues in this particular example.\n");
    }

    printf("\n=== Final result ===\n");
    printf("Parameter checks: %s\n", ok ? "PASS" : "FAIL");
    printf("This is a toy algebraic experiment, not a\n");
    printf("cryptographic security evaluation.\n");

    return ok ? 0 : 1;
}
