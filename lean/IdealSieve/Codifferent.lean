import IdealSieve.Quadratic

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## The codifferent in degree two -/

theorem integral_iff_repr {x : K} :
    IsIntegral ℤ x ↔ ∀ i, ∃ a : ℤ, (a : ℚ) = (integralBasis K).repr x i := by
  constructor
  · intro hx i
    obtain ⟨n, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp hx
    exact ⟨integralCoords K n i, (integralCoords_cast n i).symm⟩
  · intro hx
    choose a ha using hx
    let n := (integralCoords K).symm a
    have he : (n : K) = x := by
      apply (integralBasis K).repr.injective
      ext i
      rw [integralCoords_cast, show integralCoords K n = a from
        (integralCoords K).apply_symm_apply a, ha i]
    rw [← he]
    exact RingOfIntegers.isIntegral_coe n

theorem integral_aut (σ : K ≃ₐ[ℚ] K) (x : K) :
    IsIntegral ℤ (σ x) ↔ IsIntegral ℤ x := by
  refine ⟨fun h => ?_, fun h => map_isIntegral_int σ h⟩
  simpa only [AlgEquiv.symm_apply_apply] using map_isIntegral_int σ.symm h

theorem wedge_codifferent (σ : K ≃ₐ[ℚ] K)
    (ht : ∀ x : K, algebraMap ℚ K (Algebra.trace ℚ K x) = x + σ x)
    {i j : Index K} (hij : i ≠ j) (hall : ∀ k, k = i ∨ k = j) (x : K) :
    x ∈ codifferent K ↔ IsIntegral ℤ (wedge σ i j * x) := by
  rw [← integral_aut σ.symm, wedge_trace σ ht, mem_codifferent_iff_coords, integral_iff_repr]
  have ha : (integralBasis K).repr
      (coords K x i • integralBasis K j - coords K x j • integralBasis K i) j = coords K x i := by
    simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self_apply, ↓reduceIte, if_neg hij, mul_one, mul_zero, sub_zero]
  have hb : (integralBasis K).repr
      (coords K x i • integralBasis K j - coords K x j • integralBasis K i) i = -coords K x j := by
    simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self_apply, ↓reduceIte, if_neg hij.symm, mul_one, mul_zero, zero_sub]
  constructor
  · intro h k
    rcases hall k with rfl | rfl
    · obtain ⟨a,h⟩ := h j
      exact ⟨-a, by rw [hb, Int.cast_neg, h]⟩
    · rw [ha]
      exact h i
  · intro h k
    rcases hall k with rfl | rfl
    · simpa only [ha] using h j
    · obtain ⟨a,h⟩ := h i
      exact ⟨-a, by rw [Int.cast_neg, h, hb, neg_neg]⟩

theorem quadratic_codifferent [Algebra.IsQuadraticExtension ℚ K] {δ : K}
    (hδ : δ ^ 2 = (discr K : K)) (x : K) :
    x ∈ codifferent K ↔ IsIntegral ℤ (δ * x) := by
  obtain ⟨σ,ht⟩ := quadratic_trace K
  obtain ⟨i,j,hij,hall⟩ := quadratic_index K
  have he := hδ.trans (wedge_square σ ht hij hall).symm
  rw [wedge_codifferent σ ht hij hall]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl | h
  · rfl
  · rw [h, neg_mul]
    exact ⟨fun hu => hu.neg, fun hu => by simpa using hu.neg⟩

theorem codifferent_eq_line [Algebra.IsQuadraticExtension ℚ K] {δ : K}
    (hδ : δ ^ 2 = (discr K : K)) :
    codifferent K = line δ⁻¹ := by
  have hn := sqrt_discr_ne_zero hδ
  ext x
  rw [quadratic_codifferent hδ, IsIntegralClosure.isIntegral_iff (A := 𝓞 K),
    line, FractionalIdeal.mem_spanSingleton]
  apply exists_congr
  intro a
  rw [Algebra.smul_def, mul_comm δ, ← div_eq_mul_inv, div_eq_iff hn]

end IdealSieve
