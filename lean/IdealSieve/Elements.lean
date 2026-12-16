import IdealSieve.Discs

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Element power moduli over arbitrary imaginary quadratic fields -/

def elementSum (δ : K) (h : ℕ) (Q N : ℝ) (c : 𝓞 K → ℂ) :=
  ∑ q ∈ generators K Q, ∑ r ∈ reducedResidues (q ^ h),
    ‖elementTransform δ (disc K N) c r‖ ^ 2

variable [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K]

theorem element_identity {δ : K} (hδ : δ ^ 2 = (discr K : K)) (h : ℕ)
    {Q : ℝ} (hq : 0 ≤ Q) (N : ℝ) (c : 𝓞 K → ℂ) :
    elementSum δ h Q N c =
      Nat.card (𝓞 K)ˣ * ∑ I ∈ principalRoots K Q,
        ∑ α ∈ primitive (I ^ h), ‖transform (disc K N) c α‖ ^ 2 := by
  rw [elementSum, ← sum_generators hq]
  exact Finset.sum_congr rfl fun _ hq' =>
    element_power_sum hδ ((mem_generators hq).mp hq').1 h _ _

/-- Corollary 3 with the exact choice of discriminant root quantified. -/
theorem element_sieve (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε)
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : K, δ ^ 2 = (discr K : K) →
      ∀ {Q N : ℝ}, 2 ≤ Q → 1 ≤ N →
      ∀ c : 𝓞 K → ℂ, elementSum δ h Q N c ≤
        C * (N + Q ^ ((h : ℝ) + 1 + ε)) * energy (disc K N) c := by
  obtain ⟨C,hc,hC⟩ := power_sieve jr he hh
  letI : Finite (𝓞 K)ˣ := imaginary_units_finite K
  have hu : 0 < (Nat.card (𝓞 K)ˣ : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  refine ⟨Nat.card (𝓞 K)ˣ * C, mul_pos hu hc, ?_⟩
  intro δ hδ Q N hq hn c
  rw [element_identity hδ h (by linarith : 0 ≤ Q)]
  rw [mul_assoc _ C, mul_assoc (Nat.card (𝓞 K)ˣ : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hu.le
  apply le_trans _ (hC hq hn 0 c)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

end IdealSieve
