# Lean 4 formal proofs

Lean 4 (toolchain in `lean-toolchain`) with Mathlib.

* `AntiprismLean/Identity.lean`: the telescoping identity behind the decomposition
  b_{n+1} = a(P_1) + ... + a(P_n), for any additive group and two additive maps.
* `AntiprismLean/StepOne.lean`: the identity specialised to polynomials.
* `AntiprismLean/Signs.lean`: the sign transfer inequality used at the roots of h_n.
* `AntiprismLean/Data.lean`: exact integer checks of the recurrence, the table of
  Athanasiadis-Brunink-Juhnke-Kubitzke and the decomposition for 2 <= n <= 11, by `decide`.
* `AntiprismLean/Strict.lean`: the strict sign transfer (h_n and theta_{n+1} share no root)
  and the counting step in the proof of strict weak transitivity.
* `AntiprismLean/LocalSigns.lean`: for beta < 0, y = lambda (1+y) + mu (beta+y) with
  lambda, mu > 0; the expansion of y^b; the sign of a nonnegative combination (weak and
  strict), which is the sign step for the local h-polynomials; and a kernel check, for
  2 <= n <= 6, of l_{n,k,j} = Phi(y^k (x+y)^j (1+y)^{n-k-j}) and of the nonnegativity of
  its coefficients.
* `Axioms.lean`: prints the axioms used (only `propext`, `Classical.choice`, `Quot.sound`);
  `axioms_output.txt` is its output.

Build: `lake exe cache get && lake build && lake env lean Axioms.lean`.
The new files `Strict.lean` and `LocalSigns.lean` were checked with Lean 4.33.1 and a
matching Mathlib; they use only long-standing Mathlib lemmas.
