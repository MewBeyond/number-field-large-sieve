import IdealSieve.LogHeight

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Fixed-field equivalence of the two normalizations -/

/-- The same hypothesis with a free additive constant in absolute logarithmic units.
The exceptional polynomial is chosen before the tuple. -/
theorem jr_places_iff (K : Type*) [Field K] [NumberField K] :
    NumberFieldJointRadical K ↔
    ∀ m : ℕ, 0 < m → ∀ τ : ℝ, 0 < τ →
      ∃ (P : MvPolynomial (Fin m) K) (A : ℝ), P ≠ 0 ∧
        ∀ z : Fin m → K, MvPolynomial.eval z P ≠ 0 →
          (∀ i, z i ≠ 0) → (∀ i, z i ≠ 1) →
          (1 - τ) * (∑ i, absoluteLog (z i)) ≤
            (∑ᶠ w : FinitePlace K, placeStep z w) / (Module.finrank ℚ K : ℝ) + A := by
  constructor
  · intro h m hm τ hτ
    obtain ⟨P,C,hp,hc,hC⟩ := h m hm τ hτ
    exact ⟨P, Real.log C / deg K, hp, fun z h h₀ h₁ =>
      (log_conversion h₀ h₁ τ hc).mpr (hC z h h₀ h₁)⟩
  · intro h m hm τ hτ
    obtain ⟨P,A,hp,hA⟩ := h m hm τ hτ
    have hd : (deg K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (deg_pos K).ne'
    refine ⟨P, Real.exp (A * deg K), hp, Real.exp_pos _, fun z h h₀ h₁ => ?_⟩
    apply (log_conversion h₀ h₁ τ (Real.exp_pos _)).mp
    rw [Real.log_exp, mul_div_cancel_right₀ _ hd]
    exact hA z h h₀ h₁

/-- Rational coefficients in a stronger exceptional-set statement also suffice.
Any field cost that is constant on this fixed field is absorbed in A. -/
theorem jr_of_rational_polynomial (K : Type*) [Field K] [NumberField K]
    (h : ∀ m : ℕ, 0 < m → ∀ τ : ℝ, 0 < τ →
      ∃ (P : MvPolynomial (Fin m) ℚ) (A : ℝ), P ≠ 0 ∧
        ∀ z : Fin m → K, MvPolynomial.aeval z P ≠ 0 →
          (∀ i, z i ≠ 0) → (∀ i, z i ≠ 1) →
          (1 - τ) * (∑ i, absoluteLog (z i)) ≤
            (∑ᶠ w : FinitePlace K, placeStep z w) / (Module.finrank ℚ K : ℝ) + A) :
    NumberFieldJointRadical K := by
  rw [jr_places_iff]
  intro m hm τ hτ
  obtain ⟨P,A,hp,hA⟩ := h m hm τ hτ
  let f := algebraMap ℚ K
  refine ⟨MvPolynomial.map f P,A,?_,fun z h h₀ h₁ => hA z ?_ h₀ h₁⟩
  · exact (map_ne_zero_iff _ (MvPolynomial.map_injective f f.injective)).mpr hp
  · rw [MvPolynomial.eval_map] at h
    rwa [MvPolynomial.aeval_def]

end IdealSieve
