import Mathlib

/-!
# Strict interlacing

Three elementary facts behind the strict interlacing theorems of the paper.

* `sign_transfer_strict`: at a negative root `β` of `h_n`, if `(-1)^k p ≥ 0` and `(-1)^k r > 0`
  and `(β - 1) a = β r - p`, then `(-1)^k a > 0`.
* `sum_pos_of_one_pos`: a sum of nonnegative numbers one of which is positive is positive.
* `strict_chain_count`: the counting step of strict weak transitivity. Here `Eb l` and `Et l`
  are the values of `N_{g_{l+1}} - N_{g_l}` at a common negative root `β` and just to the
  right of it, and `J l` is the multiplicity of `β` as a root of `g_l`.
-/

open Finset

theorem sign_transfer_strict (β p r a : ℝ) (k : ℕ) (hβ : β < 0)
    (hp : 0 ≤ (-1) ^ k * p) (hr : 0 < (-1) ^ k * r)
    (ha : (β - 1) * a = β * r - p) : 0 < (-1) ^ k * a := by
  have h1 : (β - 1) * ((-1) ^ k * a) = β * ((-1) ^ k * r) - (-1) ^ k * p := by
    linear_combination (-1) ^ k * ha
  have h2 : (β - 1) * ((-1) ^ k * a) < 0 := by
    rw [h1]; nlinarith
  by_contra hneg
  have hneg' : (-1) ^ k * a ≤ 0 := le_of_not_gt hneg
  nlinarith

theorem sum_pos_of_one_pos {ι : Type*} (s : Finset ι) (v : ι → ℝ) (i₀ : ι) (hi : i₀ ∈ s)
    (hnn : ∀ i ∈ s, 0 ≤ v i) (hpos : 0 < v i₀) : 0 < ∑ i ∈ s, v i :=
  Finset.sum_pos' hnn ⟨i₀, hi, hpos⟩

theorem strict_chain_count (m i j : ℕ) (Eb Et J : ℕ → ℤ)
    (hEb : ∀ l < m, 0 ≤ Eb l) (hEt : ∀ l < m, 0 ≤ Et l)
    (hEb1 : ∑ l ∈ range m, Eb l ≤ 1) (hEt1 : ∑ l ∈ range m, Et l ≤ 1)
    (hstep : ∀ l < m, Eb l = Et l + J (l + 1) - J l)
    (hcons : ∀ l < m, J l * J (l + 1) = 0)
    (hends : J 0 = 1 → J m = 0)
    (hij : i < j) (hjm : j ≤ m) (hi : J i = 1) (hj : J j = 1) : False := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hj'm : j' < m := by omega
  -- the step just below `j`
  have hJj' : J j' = 0 := by
    have := hcons j' hj'm; rw [hj, mul_one] at this; exact this
  have hEbj : Eb j' = Et j' + 1 := by rw [hstep j' hj'm, hj, hJj']; ring
  have hEbj1 : 1 ≤ Eb j' := by have := hEt j' hj'm; omega
  rcases Nat.eq_zero_or_pos i with hi0 | hipos
  · -- `i = 0`: the sums telescope
    subst hi0
    have hm0 : 0 < m := by omega
    have hJ1 : J 1 = 0 := by
      have := hcons 0 hm0; rw [hi, one_mul] at this; exact this
    have hEt0 : 1 ≤ Et 0 := by
      have h := hstep 0 hm0; rw [hJ1, hi] at h; have := hEb 0 hm0; omega
    have hsumEt : 1 ≤ ∑ l ∈ range m, Et l :=
      le_trans hEt0 (Finset.single_le_sum (fun l hl => hEt l (Finset.mem_range.mp hl))
        (Finset.mem_range.mpr hm0))
    have htel : ∑ l ∈ range m, Eb l = ∑ l ∈ range m, Et l + (J m - J 0) := by
      rw [← Finset.sum_range_sub (fun l => J l) m, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun l hl => by rw [hstep l (Finset.mem_range.mp hl)]; ring)
    have hsumEb : 1 ≤ ∑ l ∈ range m, Eb l :=
      le_trans hEbj1 (Finset.single_le_sum (fun l hl => hEb l (Finset.mem_range.mp hl))
        (Finset.mem_range.mpr hj'm))
    have hJm := hends hi
    rw [htel, hJm, hi] at hsumEb
    omega
  · -- `i ≥ 1`: two different steps take the value `1` at `β`
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hi'm : i' < m := by omega
    have hJi' : J i' = 0 := by
      have := hcons i' hi'm; rw [hi, mul_one] at this; exact this
    have hEbi : 1 ≤ Eb i' := by
      have h := hstep i' hi'm; rw [hi, hJi'] at h; have := hEt i' hi'm; omega
    have hne : i' ≠ j' := by omega
    have hsub : ({i', j'} : Finset ℕ) ⊆ range m := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> exact Finset.mem_range.mpr ‹_›
    have hpair : Eb i' + Eb j' ≤ ∑ l ∈ range m, Eb l := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun l hl _ => hEb l (Finset.mem_range.mp hl))
    omega
