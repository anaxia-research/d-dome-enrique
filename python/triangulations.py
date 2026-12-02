#!/usr/bin/env python3
"""Independent check of the formula for the local h-polynomial of sd_A(Gamma).

For triangulations Gamma of the simplex 2^V obtained by random sequences of
stellar subdivisions (these are geometric triangulations), we compute the local
h-polynomial l_V(sd_A(Gamma), x) in two ways:

  (direct)   from the definition l_V = sum_W (-1)^(n-|W|) h(sd_A(Gamma)_W, x), counting
             the faces of sd_A(Gamma)_W through chains G_1 < ... < G_r of nonempty
             faces of Gamma_W with nonempty point sets V_1 in G_1 and
             V_s in G_s minus G_(s-1);
  (formula)  sum_{k,j} c_{k,j}(Gamma) Phi(y^k (x+y)^j (1+y)^(n-k-j)), where
             c_{k,j}(Gamma) = sum_{|G| = n-k} [x^j] l_G(Gamma_G, x).

It then checks that the two agree, that all c_{k,j} are nonnegative, that the
polynomial is real-rooted and that h_n interlaces it.  Standard library only.
Usage: python3 triangulations.py [trials] [seed]
"""
import os
import sys
import random
from itertools import combinations
from math import comb
from functools import lru_cache
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from antiprism_local import (add, sub, scale, mul, trim, deg, h, Fabc, interlaces,
                             real_rooted, strictly_interlaces)


def powpoly(p, e):
    r = [1]
    for _ in range(e):
        r = mul(r, p)
    return r


@lru_cache(None)
def fint(m):
    """f-polynomial of the interior faces of sd_A(sigma_m), from the chain description:
    C_m = ((1+x)^m - 1) + sum_{0<i<m} C(m,i) C_i ((1+x)^(m-i) - 1)."""
    if m == 0:
        return (1,)
    c = sub(powpoly([1, 1], m), [1])
    for i in range(1, m):
        c = add(c, scale(comb(m, i), mul(list(fint(i)), sub(powpoly([1, 1], m - i), [1]))))
    return tuple(c)


def T(fpoly, d):
    """h-polynomial of a (d-1)-dimensional complex from its f-polynomial sum f_{i-1} x^i:
    h(x) = sum_i f_{i-1} x^i (1-x)^(d-i)."""
    s = [0]
    for i, a in enumerate(fpoly):
        if a:
            s = add(s, scale(a, mul(powpoly([0, 1], i), powpoly([1, -1], d - i))))
    return s


class Triangulation:
    def __init__(self, n):
        self.n = n
        self.carrier = {i: frozenset([i]) for i in range(n)}
        self.facets = {frozenset(range(n))}
        self.next = n

    def faces(self):
        out = set()
        for F in self.facets:
            for r in range(len(F) + 1):
                for G in combinations(sorted(F), r):
                    out.add(frozenset(G))
        return out

    def car(self, G):
        c = frozenset()
        for v in G:
            c |= self.carrier[v]
        return c

    def stellar(self, G):
        z = self.next
        self.next += 1
        self.carrier[z] = self.car(G)
        new = set()
        for F in self.facets:
            if G <= F:
                for g in G:
                    new.add((F - {g}) | {z})
            else:
                new.add(F)
        self.facets = new


def local_h_of_restrictions(tri, faces):
    """dictionary W -> l_W(Gamma_W, x) for all subsets W of V."""
    n = tri.n
    hW = {}
    for r in range(n + 1):
        for W in combinations(range(n), r):
            W = frozenset(W)
            f = [0] * (r + 1)
            for G in faces:
                if tri.car(G) <= W:
                    f[len(G)] += 1
            hW[W] = T(f, r)
    lW = {}
    for W in hW:
        s = [0]
        for r in range(len(W) + 1):
            for U in combinations(sorted(W), r):
                s = add(s, scale((-1) ** (len(W) - r), hW[frozenset(U)]))
        lW[W] = s
    return lW


def direct(tri, faces):
    n = tri.n
    s = [0]
    for r in range(n + 1):
        for W in combinations(range(n), r):
            W = frozenset(W)
            f = [1]
            for G in faces:
                if G and tri.car(G) <= W:
                    f = add(f, list(fint(len(G))))
            s = add(s, scale((-1) ** (n - r), T(f, r)))
    return s


def formula(tri, faces):
    n = tri.n
    lW = local_h_of_restrictions(tri, faces)
    c = {}
    for W, l in lW.items():
        k = n - len(W)
        for j, a in enumerate(l):
            if a:
                c[(k, j)] = c.get((k, j), 0) + a
    s = [0]
    for (k, j), a in c.items():
        s = add(s, scale(a, Fabc(n - k - j, k, j)))
    return s, c


def main(argv):
    trials = int(argv[1]) if len(argv) > 1 else 60
    seed = int(argv[2]) if len(argv) > 2 else 2026
    rng = random.Random(seed)
    # sanity: f-polynomial of sd_A(sigma_n) from chains agrees with h_n
    for m in range(1, 9):
        f = [0]
        for i in range(m + 1):
            f = add(f, scale(comb(m, i), list(fint(i))))
        assert T(f, m) == list(h(m)), m
    count = 0
    for t in range(trials):
        n = rng.choice([3, 4, 4, 5, 5, 6])
        steps = rng.randint(1, {3: 8, 4: 6, 5: 4, 6: 2}[n])
        tri = Triangulation(n)
        for _ in range(steps):
            faces = [G for G in tri.faces() if len(G) >= 2]
            tri.stellar(rng.choice(sorted(faces, key=sorted)))
        faces = tri.faces()
        d = direct(tri, faces)
        fm, c = formula(tri, faces)
        assert d == fm, ("formula mismatch", n, steps)
        assert all(a >= 0 for a in c.values()), "negative c_{k,j}"
        assert real_rooted(d), "not real-rooted"
        assert interlaces(list(h(n)), d), "h_n does not interlace"
        count += 1
        print("trial %2d: n=%d, %d stellar steps, %d facets, l_V(sd_A) = %s : ok"
              % (t, n, steps, len(tri.facets), d), flush=True)
    print("ALL %d TRIANGULATIONS PASSED" % count)


if __name__ == "__main__":
    main(sys.argv)
