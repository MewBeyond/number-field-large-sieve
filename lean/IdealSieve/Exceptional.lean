import IdealSieve.Height
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Fixed marked sections and an exceptional polynomial -/

/-- The sole Diophantine hypothesis. It involves just one fixed number field.
All coordinates are allowed to repeat. -/
def NumberFieldJointRadical (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ m : ℕ, 0 < m → ∀ τ : ℝ, 0 < τ →
    ∃ (P : MvPolynomial (Fin m) K) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
      ∀ z : Fin m → K, MvPolynomial.eval z P ≠ 0 →
        (∀ i, z i ≠ 0) → (∀ i, z i ≠ 1) →
        (∏ i, height (z i)) ≤ C * mass (joint z) * ∏ i, height (z i) ^ τ

open scoped NNRat in
omit [NumberField K] in
theorem grid_bound {m : ℕ} {P : MvPolynomial (Fin m) K} (hp : P ≠ 0)
    (s : Finset K) (h : ∀ z : Fin m → K, (∀ i, z i ∈ s) → MvPolynomial.eval z P = 0) :
    s.card ≤ P.totalDegree := by
  by_cases hs : s.card = 0
  · simp [hs]
  have hg := MvPolynomial.schwartz_zippel_totalDegree hp s
  have e : (Fintype.piFinset fun _ : Fin m => s).filter
      (fun f => MvPolynomial.eval f P = 0) = Fintype.piFinset fun _ : Fin m => s :=
    Finset.filter_true_of_mem fun f hf => h f (Fintype.mem_piFinset.mp hf)
  rw [e, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, div_self (by positivity)] at hg
  have hs' : (0 : ℚ≥0) < s.card := by positivity
  exact Nat.cast_le.mp ((one_le_div hs').mp hg)

/-- With a fixed dimension and tolerance, an exterior tuple forces a bounded scale. -/
theorem scale_ceiling {m : ℕ} {W B C ε τ : ℝ}
    (hw : 0 < W) (hb : 1 ≤ B) (he : ε * m ≥ 6) (ht : τ = ε / 4)
    (hi : (B ^ ε) ^ m ≤ C * (W * B ^ 2) * W ^ m * ((W * B ^ 2) ^ τ) ^ m) :
    B ≤ C * W * W ^ m * (W ^ τ) ^ m := by
  have bp : 0 < B := zero_lt_one.trans_le hb
  have e : B ^ ε = B ^ (ε / 2) * B ^ (ε / 2) := by
    rw [← Real.rpow_add bp]; ring_nf
  have f : (B ^ 2) ^ τ = B ^ (ε / 2) := by
    rw [← Real.rpow_natCast_mul bp.le]; congr 1; push_cast; rw [ht]; ring
  have hg : B ^ 3 ≤ (B ^ (ε / 2)) ^ m := by
    rw [← Real.rpow_mul_natCast bp.le, ← Real.rpow_natCast B 3]
    apply Real.rpow_le_rpow_of_exponent_le hb
    push_cast
    linarith
  rw [e, mul_pow, Real.mul_rpow hw.le (sq_nonneg _), f, mul_pow] at hi
  have hu : (B ^ (ε / 2)) ^ m ≤ C * (W * B ^ 2) * W ^ m * (W ^ τ) ^ m := by
    rw [← mul_assoc] at hi
    exact le_of_mul_le_mul_right hi (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < B ^ 2 by positivity)
  calc
    _ = B ^ 3 := by ring
    _ ≤ _ := hg.trans hu
    _ = _ := by ring

theorem multiply_savings {m : ℕ} {H D : Fin m → ℝ} {C J W U B τ : ℝ}
    (hh : ∀ i, 0 < H i) (hd : ∀ i, 0 ≤ D i) (hc : 0 < C)
    (hw : 0 < W) (hu : 0 < U) (ht : 0 ≤ τ)
    (hb : ∀ i, H i ≤ W * B ^ 2) (hs : ∀ i, D i * U ≤ W * H i)
    (hj : J ≤ W * B ^ 2 * ∏ i, D i)
    (hi : (∏ i, H i) ≤ C * J * ∏ i, H i ^ τ) :
    U ^ m ≤ C * (W * B ^ 2) * W ^ m * ((W * B ^ 2) ^ τ) ^ m := by
  have ht' : (∏ i, H i ^ τ) ≤ ((W * B ^ 2) ^ τ) ^ m := by
    have h := Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => (Real.rpow_pos_of_pos (hh i) τ).le)
      (fun i _ => Real.rpow_le_rpow (hh i).le (hb i) ht)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hs' : (∏ i, D i) * U ^ m ≤ W ^ m * ∏ i, H i := by
    have h := Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => mul_nonneg (hd i) hu.le) (fun i _ => hs i)
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using h
  have hj' : J * U ^ m ≤ W * B ^ 2 * (W ^ m * ∏ i, H i) := by
    apply (mul_le_mul_of_nonneg_right hj (pow_nonneg hu.le m)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs' (by positivity)
  apply le_of_mul_le_mul_left _ (Finset.prod_pos (s := Finset.univ) fun i _ => hh i)
  calc
    _ ≤ (C * J * ∏ i, H i ^ τ) * U ^ m :=
      mul_le_mul_of_nonneg_right hi (pow_nonneg hu.le m)
    _ = C * (J * U ^ m) * ∏ i, H i ^ τ := by ring
    _ ≤ C * (W * B ^ 2 * (W ^ m * ∏ i, H i)) * ((W * B ^ 2) ^ τ) ^ m := by
      have hx := Finset.prod_pos (s := Finset.univ) fun i _ => hh i
      exact mul_le_mul (mul_le_mul_of_nonneg_left hj' hc.le) ht'
        (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hh i) τ).le) (by positivity)
    _ = _ := by ring

end IdealSieve
