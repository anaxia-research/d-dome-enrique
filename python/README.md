# Python checks

Python 3, standard library only. Exact integer arithmetic; interlacing is decided by
removing the greatest common divisor (which must be real-rooted) and computing the Cauchy
index of the quotient with a Sturm sequence, so no floating point is used.

* `python3 antiprism_local.py` runs all checks with the default ranges
  (`--phi 24 --ell 60 --open 60 --strict 31 --qpairs 18 --fixedk 20 --obstr 25`):
  * strict interlacing (Section 7 of the paper), 2 <= n <= 31: h_n and b_{n+1} have simple
    roots; h_n is coprime to x^{n-1} h_n(1/x), to b_{n+1} and to theta_{n+1}; h_{n-1}
    strictly interlaces h_n and a_n; b_{n+1} strictly interlaces h_n; for n <= 18 every pair
    of Q_{n-1} is strictly interlacing;
  * local h-polynomials (Sections 9 and 10), 2 <= n <= 24: p_{n,k} = Phi((x+y)^k (1+y)^{n-k})
    and l_{n,k,j} = Phi(y^k (x+y)^j (1+y)^{n-k-j}), where Phi(y^m) = l_m; h_n interlaces every
    l_{n,k,j}, strictly when k + j = n;
  * 2 <= n <= 60: l_n is symmetric, real-rooted with simple roots, coprime to h_n and strictly
    interlaced by h_n;
  * open relations, 2 <= n <= 60: l_n < l_{n+1}, h_n < l_{n+1}, lbar_n < lbar_{n+1},
    pbar_n < pbar_{n+1};
  * fixed k, n <= 20: (l_{n,k,0}, ..., l_{n,k,n-k}) is an interlacing sequence;
  * the two facts in the remark on the obstruction, n <= 25: h_n interlaces p_{n+1,j}
    exactly for j <= 2, and p_{n-1,1} < 0 at the largest root of h_n (n >= 3).
  Negative controls are run first.
* `python3 triangulations.py [trials] [seed]` builds random triangulations of simplices
  by stellar subdivisions (3 <= |V| <= 6), computes the local h-polynomial of their antiprism
  triangulation directly from the definition (counting faces through chains), and checks
  the decomposition formula, the nonnegativity of the coefficients c_{k,j}, real-rootedness
  and interlacing by h_n.
* `results_checks.txt` (18933 checks) and `results_triangulations.txt` (200 trials, seed
  2026) are the outputs.
