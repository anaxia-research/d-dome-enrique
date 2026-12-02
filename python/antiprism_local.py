#!/usr/bin/env python3
"""Exact checks for the local h-polynomials of antiprism triangulations.

Standard library only.  Polynomials in x are lists of Python integers, constant
term first.  Interlacing is decided exactly: after removing the greatest common
divisor c (which must be real-rooted), f interlaces g if and only if the Cauchy
index of f/g over the real line equals deg g, and the Cauchy index is computed
from a Sturm sequence with positive rescalings only.  No floating point is used.

Notation (as in the paper):
  h_n          h-polynomial of the antiprism triangulation of the (n-1)-simplex,
  p_{n,k}      the polynomials with h(sd_A(Delta)) = sum_k h_k(Delta) p_{n,k},
  l_n          the local h-polynomial of sd_A(sigma_n),
  l_{n,k,j}    = sum_i (-1)^i C(k,i) p_{n-i,j}   (Athanasiadis, Combinatorica 45),
  Phi          the linear map y^m -> l_m on polynomials in y with coefficients
               in Z[x], so that h_n = Phi((1+y)^n), p_{n,k} = Phi((x+y)^k (1+y)^(n-k)),
  lbar_n, pbar_n  the normalised polynomials of ABJK, Conjectures 5.8(b) and 5.6.
"""
import sys
from functools import lru_cache
from math import comb, factorial

# ---------------------------------------------------------------- polynomials
def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p if p else [0]


def deg(p):
    p = trim(p)
    return -1 if p == [0] else len(p) - 1


def add(p, q):
    n = max(len(p), len(q))
    return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)])


def scale(c, p):
    return trim([c * a for a in p])


def sub(p, q):
    return add(p, scale(-1, q))


def mul(p, q):
    if deg(p) < 0 or deg(q) < 0:
        return [0]
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return trim(r)


def shift(p, k=1):
    return trim([0] * k + list(p))


def rev(p, d):
    p = trim(p)
    assert deg(p) <= d
    q = p + [0] * (d + 1 - len(p))
    return trim(q[::-1])


def lc(p):
    return trim(p)[-1]


def content(p):
    from math import gcd
    g = 0
    for a in p:
        g = gcd(g, abs(a))
    return g


def primitive(p):
    p = trim(p)
    g = content(p)
    if g == 0:
        return p
    p = [a // g for a in p]
    if p[-1] < 0:
        p = [-a for a in p]
    return p


def prem_pos(a, b):
    """A positive multiple of the remainder of a modulo b (integers)."""
    a = trim(a)
    b = trim(b)
    db = deg(b)
    lb = b[-1]
    m = abs(lb)
    sgn = 1 if lb > 0 else -1
    while deg(a) >= db and deg(a) >= 0:
        k = deg(a) - db
        la = a[-1]
        # a <- m*a - sgn*la*x^k*b   (kills the leading term, multiplier m > 0)
        a = sub(scale(m, a), shift(scale(sgn * la, b), k))
    return a


def divexact(a, b):
    """Exact quotient a / b over the integers (asserts zero remainder)."""
    a = trim(a)
    b = trim(b)
    q = [0] * max(deg(a) - deg(b) + 1, 1)
    while deg(a) >= deg(b) and deg(a) >= 0:
        k = deg(a) - deg(b)
        c, r = divmod(a[-1], b[-1])
        assert r == 0, "inexact division"
        q[k] = c
        a = sub(a, shift(scale(c, b), k))
    assert deg(a) < 0, "inexact division"
    return trim(q)


def pgcd(a, b):
    a, b = primitive(a), primitive(b)
    if deg(a) < deg(b):
        a, b = b, a
    while deg(b) >= 0:
        r = prem_pos(a, b)
        a, b = b, (primitive(r) if deg(r) >= 0 else [0])
    return primitive(a)


def deriv(p):
    return trim([i * p[i] for i in range(1, len(p))]) if len(p) > 1 else [0]


def sign_at_inf(p, s):
    """sign of p at +infinity (s=1) or -infinity (s=-1)."""
    p = trim(p)
    d = deg(p)
    if d < 0:
        return 0
    return (1 if p[-1] > 0 else -1) * (s ** d)


def variations(seq, s):
    v = [sign_at_inf(q, s) for q in seq]
    v = [t for t in v if t != 0]
    return sum(1 for i in range(len(v) - 1) if v[i] != v[i + 1])


def sturm_seq(p0, p1):
    seq = [trim(p0), trim(p1)]
    while deg(seq[-1]) > 0:
        r = prem_pos(seq[-2], seq[-1])
        if deg(r) < 0:
            break
        q = scale(-1, r)
        g = content(q)                 # dividing by a positive number keeps all signs
        seq.append([a // g for a in q])
    return seq


def cauchy_index(f, g):
    """Cauchy index of f/g over the real line (f, g coprime)."""
    seq = sturm_seq(g, f)
    return variations(seq, -1) - variations(seq, 1)


def n_distinct_real(p):
    if deg(p) <= 0:
        return 0
    seq = sturm_seq(p, deriv(p))
    return variations(seq, -1) - variations(seq, 1)


def real_rooted(p):
    p = trim(p)
    if deg(p) <= 0:
        return True
    g = pgcd(p, deriv(p))
    sq = divexact(primitive(p), g)
    return n_distinct_real(sq) == deg(sq) and real_rooted(g)


def interlaces(f, g):
    """f interlaces g: roots ... <= a2 <= b2 <= a1 <= b1 (b = roots of g).
    Both must be nonzero with positive leading coefficients."""
    f, g = trim(f), trim(g)
    if deg(f) < 0 or deg(g) < 0 or lc(f) <= 0 or lc(g) <= 0:
        return False
    if deg(g) not in (deg(f), deg(f) + 1):
        return False
    c = pgcd(f, g)
    if not real_rooted(c):
        return False
    f2, g2 = divexact(f, c), divexact(g, c)
    if deg(g2) == 0:
        return deg(f2) == 0
    return cauchy_index(f2, g2) == deg(g2)


def strictly_interlaces(f, g):
    """f interlaces g and f, g have no common negative root (common root 0 allowed)."""
    if not interlaces(f, g):
        return False
    c = pgcd(f, g)
    return all(a == 0 for a in c[:-1])   # c is a power of x


# ---------------------------------------------------------- antiprism data
@lru_cache(None)
def h(n):
    if n == 0:
        return (1,)
    s = [0]
    for k in range(n):
        s = add(s, scale(comb(n, k), rev(list(h(k)), k)))
    return tuple(s)


@lru_cache(None)
def p(n, k):
    """p_{n,0} = h_n and p_{n,k} = p_{n,k-1} + (x-1) p_{n-1,k-1}."""
    if k == 0:
        return h(n)
    return tuple(add(list(p(n, k - 1)), mul([-1, 1], list(p(n - 1, k - 1)))))


@lru_cache(None)
def ell(n):
    s = [0]
    for i in range(n + 1):
        s = add(s, scale((-1) ** (n - i) * comb(n, i), list(h(i))))
    return tuple(s)


@lru_cache(None)
def lnkj(n, k, j):
    """Athanasiadis' l_{n,k,j} = sum_{i=0}^k (-1)^i C(k,i) p_{n-i,j}, for k + j <= n."""
    s = [0]
    for i in range(k + 1):
        s = add(s, scale((-1) ** i * comb(k, i), list(p(n - i, j))))
    return tuple(s)


def ypoly_forms(a, b, c):
    """(1+y)^a y^b (x+y)^c as a list (index m = power of y) of x-polynomials."""
    g = [[1]]
    def mulform(g, const):          # multiply by (const + y), const an x-polynomial
        r = [[0] for _ in range(len(g) + 1)]
        for m, cm in enumerate(g):
            r[m] = add(r[m], mul(const, cm))
            r[m + 1] = add(r[m + 1], cm)
        return r
    for _ in range(a):
        g = mulform(g, [1])
    for _ in range(b):
        g = mulform(g, [0])
    for _ in range(c):
        g = mulform(g, [0, 1])
    return g


def Phi(g):
    s = [0]
    for m, cm in enumerate(g):
        if deg(cm) >= 0:
            s = add(s, mul(cm, list(ell(m))))
    return s


def Fabc(a, b, c):
    return Phi(ypoly_forms(a, b, c))


@lru_cache(None)
def stir(n, k):
    if n == 0 and k == 0:
        return 1
    if n == 0 or k == 0:
        return 0
    return k * stir(n - 1, k) + stir(n - 1, k - 1)


def lbarc(n, k):
    return sum(factorial(j) ** 2 * stir(k, j) * stir(n - k, j) for j in range(n + 1))


@lru_cache(None)
def lbar(n):
    return tuple(trim([lbarc(n, k) for k in range(n + 1)]))


@lru_cache(None)
def pbar(n):
    return tuple(trim([sum(comb(n - k, i) * lbarc(n - i, k) for i in range(n - k + 1))
                       for k in range(n + 1)]))


def bpoly(n):
    return divexact(sub(list(h(n)), rev(list(h(n)), n - 1)), [-1, 1])


def theta(n):
    return shift(bpoly(n), 1)


def q(n, r):
    """q_{n,r} = sum_k C(n,k) x^(k+r) h_{k+r}(1/x)  (ABJK)."""
    s = [0]
    for k in range(n + 1):
        s = add(s, scale(comb(n, k), rev(list(h(k + r)), k + r)))
    return s


def apoly(n):
    """a_n = (h_n - x rev_{n-1} h_n)/(1 - x) = h(sd_A(boundary of sigma_n))."""
    return divexact(sub(list(h(n)), shift(rev(list(h(n)), n - 1), 1)), [1, -1])


def squarefree(p):
    return deg(pgcd(p, deriv(p))) == 0


def peval_frac(p, t):
    from fractions import Fraction
    v = Fraction(0)
    for a in reversed(p):
        v = v * t + a
    return v


def count_roots_in(seq, a, b):
    """distinct roots in (a, b] from a Sturm sequence (a, b rationals, not roots)."""
    def var(t):
        v = [peval_frac(q_, t) for q_ in seq]
        v = [1 if x > 0 else -1 for x in v if x != 0]
        return sum(1 for i in range(len(v) - 1) if v[i] != v[i + 1])
    return var(a) - var(b)


def sign_at_largest_root(g, f):
    """Sign of g at the largest real root of the squarefree polynomial f
    (exact: bisection with Sturm counts until g has no root in the interval)."""
    from fractions import Fraction
    sf = sturm_seq(f, deriv(f))
    sg = sturm_seq(g, deriv(g)) if deg(g) > 0 else None
    B = Fraction(1 + max(abs(Fraction(c, f[-1])) for c in f[:-1]))
    a, b = -B, B
    # shrink to the largest root: find the interval (a, b] containing exactly the largest root
    while True:
        m = (a + b) / 2
        if count_roots_in(sf, m, b) >= 1:
            a = m
        else:
            b = m
        if count_roots_in(sf, a, b) == 1 and (sg is None or count_roots_in(sg, a, b) == 0):
            if peval_frac(f, b) != 0 and peval_frac(f, a) != 0:
                break
    v = peval_frac(g, b)
    return (v > 0) - (v < 0)


# ------------------------------------------------------------------- checks
class Counter:
    def __init__(self):
        self.n = 0

    def ok(self, cond, msg):
        if not cond:
            raise SystemExit("FAILED: " + msg)
        self.n += 1


def negative_controls():
    """Wrong inputs must be rejected."""
    assert interlaces([1, 1], [0, 3, 1])           # -1 vs {0,-3}
    assert not interlaces([1, 3, 1], [1, 1, 1])    # non-real-rooted g
    assert not interlaces([0, 3, 1], [1, 1])       # degree too large
    assert interlaces([3, 4, 1], [2, 3, 1])        # roots {-1,-3} then {-1,-2}: -3 <= -2 <= -1 <= -1
    assert not interlaces([2, 3, 1], [3, 4, 1])    # wrong order
    assert not strictly_interlaces([3, 4, 1], [2, 3, 1])   # common root -1
    assert not interlaces([1, 4], [1, 3])          # -1/4 > -1/3: wrong order
    assert interlaces([1, 3], [1, 4])
    assert strictly_interlaces([1, 1], [0, 3, 1])
    assert not real_rooted([1, 0, 1])
    assert real_rooted([1, 2, 1])


def main(argv):
    import argparse
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--phi", type=int, default=24, help="l_{n,k,j} = Phi(...) and h_n < l_{n,k,j} for n <= PHI")
    ap.add_argument("--ell", type=int, default=60, help="l_n real-rooted, h_n strictly interlaces l_n, n <= ELL")
    ap.add_argument("--open", type=int, default=60, help="open relations l_n<l_{n+1}, h_n<l_{n+1}, lbar, pbar, n <= OPEN")
    ap.add_argument("--strict", type=int, default=31, help="strict interlacing statements of Section 7, n <= STRICT")
    ap.add_argument("--qpairs", type=int, default=18, help="every pair of Q_{n-1} strictly interlacing, n <= QPAIRS")
    ap.add_argument("--fixedk", type=int, default=20, help="(l_{n,k,j})_j interlacing for fixed k, n <= FIXEDK")
    ap.add_argument("--obstr", type=int, default=25, help="facts quoted in the obstruction remark, n <= OBSTR")
    ap.add_argument("--start", type=int, default=2, help="first n")
    a = ap.parse_args(argv[1:])
    C = Counter()
    negative_controls()
    C.ok(list(h(3)) == [1, 9, 3] and list(h(4)) == [1, 28, 42, 4], "h_3, h_4")
    C.ok(list(ell(4)) == [0, 4, 30, 4], "l_4")
    top = max(a.phi, a.ell, a.open, a.strict, a.qpairs, a.fixedk, a.obstr)
    for n in range(max(a.start, 2), top + 1):
        msgs = []
        hn = list(h(n))
        if n <= a.phi:
            # Lemma: l_{n,k,j} = Phi(y^k (x+y)^j (1+y)^{n-k-j});  Theorem: h_n < Phi(...)
            for k in range(n + 1):
                for j in range(n - k + 1):
                    f = Fabc(n - k - j, k, j)
                    C.ok(f == list(lnkj(n, k, j)), "l_{%d,%d,%d} = Phi(...)" % (n, k, j))
                    C.ok(min(f) >= 0 and deg(f) in (n - 1, n), "coefficients/degree of l_{%d,%d,%d}" % (n, k, j))
                    C.ok(interlaces(hn, f), "h_%d < l_{%d,%d,%d}" % (n, n, k, j))
                    if n - k - j == 0:
                        C.ok(strictly_interlaces(hn, f), "h_%d strictly < l_{%d,%d,%d}" % (n, n, k, j))
            for k in range(n + 1):     # p_{n,k} = Phi((x+y)^k (1+y)^(n-k))
                C.ok(Fabc(n - k, 0, k) == list(p(n, k)), "p_{%d,%d} = Phi(...)" % (n, k))
            msgs.append("Phi")
        if n <= a.ell:
            l = list(ell(n))
            C.ok(rev(l, n) == l and l[0] == 0 and deg(l) == n - 1 and lc(l) == n and l[1] == n, "l_%d symmetric" % n)
            C.ok(real_rooted(l) and squarefree(l), "l_%d real-rooted with simple roots" % n)
            C.ok(strictly_interlaces(hn, l), "h_%d strictly interlaces l_%d" % (n, n))
            C.ok(pgcd(hn, l) == [1], "h_%d coprime to l_%d" % (n, n))
            msgs.append("l_n")
        if n <= a.open:
            C.ok(interlaces(list(ell(n)), list(ell(n + 1))), "l_%d < l_%d" % (n, n + 1))
            C.ok(interlaces(hn, list(ell(n + 1))), "h_%d < l_%d" % (n, n + 1))
            C.ok(interlaces(list(lbar(n)), list(lbar(n + 1))), "lbar_%d < lbar_%d" % (n, n + 1))
            C.ok(interlaces(list(pbar(n)), list(pbar(n + 1))), "pbar_%d < pbar_%d" % (n, n + 1))
            msgs.append("open")
        if n <= a.strict:
            b1 = bpoly(n + 1)
            C.ok(squarefree(hn) and squarefree(b1), "h_%d, b_%d squarefree" % (n, n + 1))
            C.ok(pgcd(hn, rev(hn, n - 1)) == [1], "h_%d coprime to its reverse" % n)
            C.ok(pgcd(hn, b1) == [1] and pgcd(hn, theta(n + 1)) == [1], "h_%d coprime to b, theta" % n)
            C.ok(strictly_interlaces(list(h(n - 1)), hn), "h_%d strictly < h_%d" % (n - 1, n))
            C.ok(strictly_interlaces(list(h(n - 1)), apoly(n)), "h_%d strictly < a_%d" % (n - 1, n))
            C.ok(strictly_interlaces(b1, hn), "b_%d strictly < h_%d" % (n + 1, n))
            msgs.append("strict")
        if n <= a.qpairs:
            f = [q(n - 1 - j, j) for j in range(n)] + [q(0, n)]
            for i in range(n + 1):
                for j in range(i + 1, n + 1):
                    C.ok(strictly_interlaces(f[i], f[j]), "Q_%d pair (%d,%d) strict" % (n - 1, i, j))
            msgs.append("Q pairs")
        if n <= a.fixedk:
            for k in range(1, n + 1):
                seqk = [list(lnkj(n, k, j)) for j in range(n - k + 1)]
                for i in range(len(seqk)):
                    for j in range(i + 1, len(seqk)):
                        C.ok(interlaces(seqk[i], seqk[j]), "fixed k=%d: (%d,%d), n=%d" % (k, i, j, n))
            msgs.append("fixed k")
        if n <= a.obstr and n >= 2:
            for j in range(n + 2):
                C.ok(interlaces(hn, list(p(n + 1, j))) == (j <= 2), "h_%d vs p_{%d,%d}" % (n, n + 1, j))
            if n >= 3:
                # at the largest root b_1 of h_n:  p_{n-1,1}(b_1) < 0, so that, by
                # p_{n,2} - p_{n,1} = (x-1) p_{n-1,1},  -p_{n,1}(b_1) > -p_{n,2}(b_1):
                # the numbers (-1)^k p_{n,t}(b_k) are not increasing in t
                C.ok(sign_at_largest_root(list(p(n - 1, 1)), hn) == -1, "p_{%d,1} < 0 at the largest root of h_%d" % (n - 1, n))
                C.ok(sign_at_largest_root(sub(list(p(n, 1)), list(p(n, 2))), hn) == -1,
                     "p_{%d,1} - p_{%d,2} < 0 at the largest root of h_%d" % (n, n, n))
            msgs.append("obstruction")
        print("n = %d ok (%s; checks so far: %d)" % (n, ", ".join(msgs), C.n), flush=True)
    print("ALL %d CHECKS PASSED (Phi: n<=%d; l_n: n<=%d; open relations: n<=%d; strict: n<=%d; "
          "Q pairs: n<=%d; fixed k: n<=%d; obstruction: n<=%d; from n=%d)"
          % (C.n, a.phi, a.ell, a.open, a.strict, a.qpairs, a.fixedk, a.obstr, a.start))


if __name__ == "__main__":
    main(sys.argv)
