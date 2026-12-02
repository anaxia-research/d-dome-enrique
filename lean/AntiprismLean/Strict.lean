import Mathlib

/-!
# Strict interlacing: the two finite steps

* `strict_sign_transfer`: the strict form of `sign_transfer`, used to show that `h_n` and
  `θ_{n+1}` have no common root: if `β < 0`, `(-1)^k p ≥ 0`, `(-1)^k r > 0` and
  `(β - 1) a = β r - p`, then `(-1)^k a > 0`.
* `strict_trans_counting`: the counting step in the proof of strict weak transitivity.
  `Eb l` and `Et l` stand for the values `E_l(β)` and `E_l(t⁺)` of the differences
  `E_l = N_{g_{l+1}} - N_{g_l}` of root-counting functions, and `J l ∈ {0,1}` for the
  multiplicity of `β` as a root of `g_l`.  A common negative root of `g_i` and `g_j`
  (`i < j`) is impossible.
-/

open Finset

theorem strict_sign_transfer (β p r a : ℝ) (k : ℕ) (hβ : β < 0)
    (hp : 0 ≤ (-1) ^ k * p) (hr : 0 < (-1) ^ k * r)
    (ha : (β - 1) * a = β * r - p) : 0 < (-1) ^ k * a := by
  have h1 : (β - 1) * ((-1) ^ k * a) = β * ((-1) ^ k * r) - (-1) ^ k * p := by
    linear_combination (-1) ^ k * ha
  have h2 : (β - 1) * ((-1) ^ k * a) < 0 := by
    rw [h1]; nlinarith
  by_contra hneg
  have hneg' : (-1) ^ k * a ≤ 0 := le_of_not_gt hneg
  nlinarith

theorem strict_trans_counting (m i j : ℕ) (Eb Et J : ℕ → ℤ)
    (hij : i < j) (hjm : j ≤ m)
    (hEb : ∀ l ∈ range m, 0 ≤ Eb l) (hEt : ∀ l ∈ range m, 0 ≤ Et l)
    (hsb : ∑ l ∈ range m, Eb l ≤ 1) (hst : ∑ l ∈ range m, Et l ≤ 1)
    (hrel : ∀ l ∈ range m, Eb l = Et l + (J (l + 1) - J l))
    (hJJ : ∀ l ∈ range m, J l * J (l + 1) = 0)
    (hJi : J i = 1) (hJj : J j = 1) (hJm : i = 0 → J m = 0) : False := by
  have hjm' : j - 1 ∈ range m := Finset.mem_range.mpr (by omega)
  have hJj1 : J (j - 1) = 0 := by
    have h := hJJ (j - 1) hjm'
    rw [show j - 1 + 1 = j by omega, hJj, mul_one] at h
    exact h
  have hEbj : 1 ≤ Eb (j - 1) := by
    rw [hrel _ hjm', show j - 1 + 1 = j by omega, hJj, hJj1]
    linarith [hEt _ hjm']
  rcases Nat.eq_zero_or_pos i with hi | hi
  · have htel : ∑ l ∈ range m, Eb l = ∑ l ∈ range m, Et l + (J m - J 0) := by
      rw [Finset.sum_congr rfl hrel, Finset.sum_add_distrib, Finset.sum_range_sub]
    have h1 : Eb (j - 1) ≤ ∑ l ∈ range m, Eb l := Finset.single_le_sum hEb hjm'
    have hJ0 : J 0 = 1 := by rw [← hi]; exact hJi
    have hJm' := hJm hi
    linarith
  · have hi' : i - 1 ∈ range m := Finset.mem_range.mpr (by omega)
    have hJi1 : J (i - 1) = 0 := by
      have h := hJJ (i - 1) hi'
      rw [show i - 1 + 1 = i by omega, hJi, mul_one] at h
      exact h
    have hEbi : 1 ≤ Eb (i - 1) := by
      rw [hrel _ hi', show i - 1 + 1 = i by omega, hJi, hJi1]
      linarith [hEt _ hi']
    have hne : i - 1 ≠ j - 1 := by omega
    have hsub : ({i - 1, j - 1} : Finset ℕ) ⊆ range m := by
      intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]; exact hi'
      · rw [Finset.mem_singleton.mp h]; exact hjm'
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l hl _ => hEb l hl)
    rw [Finset.sum_pair hne] at h2
    linarith
