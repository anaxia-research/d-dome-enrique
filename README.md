# Antiprism triangulations have real-rooted h-polynomials

Code accompanying the paper of the same title by Deep Bhattacharjee. The paper proves
Conjectures 1.1 and 5.3 of Athanasiadis, Brunink and Juhnke-Kubitzke,
*Combinatorics of antiprism triangulations*, Discrete Comput. Geom. 68 (2022) 72-106,
shows that the interlacing in Conjecture 5.3 is strict, and proves that the local
h-polynomial of the antiprism triangulation of a simplex, and of every triangulation of a
simplex, is real-rooted (the real-rootedness part of their Conjecture 5.8(a) and the
antiprism part of Question 6.3 of Athanasiadis, Tohoku Math. J. 78 (2026)).

* `lean/`: Lean 4 + Mathlib formal proofs of the general identity, the sign lemmas
  (weak and strict), the counting step of strict weak transitivity, the sign step for
  the local h-polynomials, and kernel-checked finite data (standard axioms only).
* `julia/`: exact Julia checks of all identities and interlacing relations of the proof
  for n <= 18, and of the local h-polynomial for n <= 40.
* `python/`: exact checks (standard library only) for the strict interlacing statements,
  the real-rootedness of the local h-polynomials, the open relations for n <= 60, and an
  independent check on random triangulations of simplices.

Every check uses exact integer arithmetic; interlacing is decided with Sturm sequences.

Contact: egspl@proton.me
