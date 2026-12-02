# Antiprism triangulations have real-rooted h-polynomials

Code accompanying the paper of the same title by Deep Bhattacharjee. The paper proves
Conjectures 1.1 and 5.3 of Athanasiadis, Brunink and Juhnke-Kubitzke,
*Combinatorics of antiprism triangulations*, Discrete Comput. Geom. 68 (2022) 72–106, and shows
that the interlacing of Conjecture 5.3 is strict: h_n has simple roots and shares no root with
theta_{n+1}.

* `lean/`: Lean 4 + Mathlib certificate of the general identity, the sign lemma and the
  finite data (kernel-checked, standard axioms only).
* `julia/`: exact Julia verification of all identities and interlacing relations for n <= 18,
  of the local h-polynomial statements for n <= 40 and of strict interlacing for n <= 31.

Contact: egspl@proton.me
