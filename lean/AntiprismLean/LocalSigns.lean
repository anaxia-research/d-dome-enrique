import Mathlib
import AntiprismLean.Data

/-!
# Sign steps for the local h-polynomials

The real-rootedness of the local `h`-polynomial `ℓ_n` of the antiprism triangulation of
the simplex (and of every `ℓ_V(sd_A(Γ), x)`) rests on three elementary facts, proved here.

* `convex_split`: at a negative number `β` the linear form `y` is a positive combination
  `λ (1 + y) + μ (β + y)` with `λ = -β / (1 - β)` and `μ = 1 / (1 - β)`.
* `y_pow_expansion`: hence `y ^ b = ∑ C(b,i) λ^i μ^(b-i) (1+y)^i (β+y)^(b-i)`.
* `local_sign`, `local_sign_strict`: a nonnegative combination of numbers that all carry the
  sign `(-1)^k` carries that sign, strictly if one term with a positive weight is nonzero.

Finally `AntiprismLocalData.checks` verifies by kernel evaluation (`decide`) that for
`2 ≤ n ≤ 6` and all `k + j ≤ n` the polynomial
`ℓ_{n,k,j} = ∑_i (-1)^i C(k,i) p_{n-i,j}` equals `Φ(y^k (x+y)^j (1+y)^(n-k-j))`, where `Φ`
is the linear map `y^m ↦ ℓ_m`, and that it has nonnegative coefficients.
-/

open Finset

theorem convex_split (β y : ℝ) (hβ : β < 0) :
    0 < -β / (1 - β) ∧ 0 < 1 / (1 - β) ∧
      y = (-β / (1 - β)) * (1 + y) + (1 / (1 - β)) * (β + y) := by
  have h1 : (0 : ℝ) < 1 - β := by linarith
  have hne : (1 - β) ≠ 0 := ne_of_gt h1
  refine ⟨div_pos (by linarith) h1, div_pos one_pos h1, ?_⟩
  field_simp
  ring

theorem y_pow_expansion (β y : ℝ) (hβ : β < 0) (b : ℕ) :
    y ^ b = ∑ i ∈ range (b + 1), (b.choose i : ℝ) * (-β / (1 - β)) ^ i *
      (1 / (1 - β)) ^ (b - i) * ((1 + y) ^ i * (β + y) ^ (b - i)) := by
  obtain ⟨-, -, h⟩ := convex_split β y hβ
  conv_lhs => rw [h]
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, mul_pow]
  ring

theorem sign_nonneg_comb {ι : Type*} (s : Finset ι) (k : ℕ) (w v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, 0 ≤ (-1) ^ k * v i) :
    0 ≤ (-1) ^ k * ∑ i ∈ s, w i * v i := by
  rw [Finset.mul_sum]
  apply Finset.sum_nonneg
  intro i hi
  have h := mul_nonneg (hw i hi) (hv i hi)
  have e : (-1 : ℝ) ^ k * (w i * v i) = w i * ((-1) ^ k * v i) := by ring
  rw [e]
  exact h

theorem sign_pos_comb {ι : Type*} (s : Finset ι) (k : ℕ) (w v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, 0 ≤ (-1) ^ k * v i)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (hw₀ : 0 < w i₀) (hv₀ : 0 < (-1) ^ k * v i₀) :
    0 < (-1) ^ k * ∑ i ∈ s, w i * v i := by
  rw [Finset.mul_sum]
  have e : ∀ i, (-1 : ℝ) ^ k * (w i * v i) = w i * ((-1) ^ k * v i) := fun i => by ring
  simp only [e]
  apply Finset.sum_pos'
  · intro i hi
    exact mul_nonneg (hw i hi) (hv i hi)
  · exact ⟨i₀, hi₀, mul_pos hw₀ hv₀⟩

/-- The sign step of the theorem on `Φ((1+y)^a y^b (x+y)^c)`: if all values `P j`
(standing for `p_{n,j}(β)`) carry the sign `(-1)^k`, so does
`∑_i C(b,i) λ^i μ^(b-i) P (n-a-i)`. -/
theorem local_sign (β : ℝ) (hβ : β < 0) (k a b n : ℕ) (P : ℕ → ℝ)
    (hP : ∀ j, 0 ≤ (-1) ^ k * P j) :
    0 ≤ (-1) ^ k * ∑ i ∈ range (b + 1),
      (b.choose i : ℝ) * (-β / (1 - β)) ^ i * (1 / (1 - β)) ^ (b - i) * P (n - a - i) := by
  obtain ⟨hl, hm, -⟩ := convex_split β 0 hβ
  apply sign_nonneg_comb (range (b + 1)) k
    (fun i => (b.choose i : ℝ) * (-β / (1 - β)) ^ i * (1 / (1 - β)) ^ (b - i))
    (fun i => P (n - a - i))
  · intro i _
    have hc : (0 : ℝ) ≤ (b.choose i : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg hc (pow_nonneg hl.le i)) (pow_nonneg hm.le _)
  · intro i _
    exact hP _

/-- Strict form: if moreover the term `i = 0`, that is `P (n - a)`, is nonzero, the sign is
strict (this gives `h_n` strictly interlacing `ℓ_n`, where `P n = p_{n,n}(β) ≠ 0`). -/
theorem local_sign_strict (β : ℝ) (hβ : β < 0) (k a b n : ℕ) (P : ℕ → ℝ)
    (hP : ∀ j, 0 ≤ (-1) ^ k * P j) (h0 : 0 < (-1) ^ k * P (n - a)) :
    0 < (-1) ^ k * ∑ i ∈ range (b + 1),
      (b.choose i : ℝ) * (-β / (1 - β)) ^ i * (1 / (1 - β)) ^ (b - i) * P (n - a - i) := by
  obtain ⟨hl, hm, -⟩ := convex_split β 0 hβ
  refine sign_pos_comb (range (b + 1)) k
    (fun i => (b.choose i : ℝ) * (-β / (1 - β)) ^ i * (1 / (1 - β)) ^ (b - i))
    (fun i => P (n - a - i)) ?_ ?_ 0 (by simp) ?_ ?_
  · intro i _
    have hc : (0 : ℝ) ≤ (b.choose i : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg hc (pow_nonneg hl.le i)) (pow_nonneg hm.le _)
  · intro i _
    exact hP _
  · show (0 : ℝ) < (b.choose 0 : ℝ) * (-β / (1 - β)) ^ 0 * (1 / (1 - β)) ^ (b - 0)
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    exact pow_pos hm b
  · show (0 : ℝ) < (-1) ^ k * P (n - a - 0)
    simpa using h0

namespace AntiprismLocalData

open AntiprismData

def pmul (p q : List Int) : List Int :=
  trim ((List.range p.length).foldl
    (fun s i => padd s ((List.replicate i 0) ++ pscale (p.getD i 0) q)) [])

/-- `ℓ_n = ∑_i (-1)^(n-i) C(n,i) h_i`. -/
def ell (n : Nat) : List Int :=
  trim ((List.range (n + 1)).foldl
    (fun s i => padd s (pscale ((-1) ^ (n - i) * binom n i) (h i))) [])

def ELL : List (List Int) := (List.range 8).map ell

/-- `p_{n,0} = h_n`, `p_{n,k+1} = p_{n,k} + (x - 1) p_{n-1,k}`. -/
def pp : Nat → Nat → List Int
  | n, 0 => h n
  | n, k + 1 => trim (padd (pp n k) (pmul [-1, 1] (pp (n - 1) k)))

/-- Athanasiadis' `ℓ_{n,k,j} = ∑_i (-1)^i C(k,i) p_{n-i,j}`. -/
def lnkj (n k j : Nat) : List Int :=
  trim ((List.range (k + 1)).foldl
    (fun s i => padd s (pscale ((-1) ^ i * binom k i) (pp (n - i) j))) [])

/-- Multiply a polynomial in `y` (list of `x`-polynomials) by `c + y`. -/
def mulForm (c : List Int) (g : List (List Int)) : List (List Int) :=
  (List.range (g.length + 1)).map fun m =>
    trim (padd (pmul c (g.getD m [])) (if m = 0 then [] else g.getD (m - 1) []))

def forms (a b c : Nat) : List (List Int) :=
  let g1 := (List.range a).foldl (fun g _ => mulForm [1] g) [[1]]
  let g2 := (List.range b).foldl (fun g _ => mulForm [0] g) g1
  (List.range c).foldl (fun g _ => mulForm [0, 1] g) g2

def Phi (g : List (List Int)) : List Int :=
  trim ((List.range g.length).foldl (fun s m => padd s (pmul (g.getD m []) (ELL.getD m []))) [])

def checkN (n : Nat) : Bool :=
  (List.range (n + 1)).all fun k =>
    (List.range (n + 1 - k)).all fun j =>
      lnkj n k j == Phi (forms (n - k - j) k j) && (lnkj n k j).all (· ≥ 0)

theorem ell_small : ell 4 = [0, 4, 30, 4] ∧ ell 5 = [0, 5, 130, 130, 5] := by decide

theorem checks : (List.range 5).all (fun k => checkN (k + 2)) = true := by decide

end AntiprismLocalData
