import IdealSieve.PrincipalCharacters

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## From the residue sum to the character sum -/

variable [Algebra.IsQuadraticExtension ℚ K]

theorem residuePoint_onto {δ : K} (hδ : δ ^ 2 = (discr K : K))
    {q : 𝓞 K} (hq : q ≠ 0) {α : Freq K} (hα : q ∈ conductor α) :
    ∃ r : Residue q, residuePoint δ r = α := by
  obtain ⟨x,rfl⟩ := project_surjective α
  rw [mem_conductor_project, quadratic_codifferent hδ,
    IsIntegralClosure.isIntegral_iff (A := 𝓞 K)] at hα
  obtain ⟨a,ha⟩ := hα
  refine ⟨Ideal.Quotient.mk (principal q) a, ?_⟩
  rw [residuePoint_mk hδ hq]
  apply congrArg project
  apply (div_eq_iff (mul_ne_zero (sqrt_discr_ne_zero hδ) (coe_nonzero hq))).mpr
  rw [RingOfIntegers.coe_eq_algebraMap a, ha]
  ring

theorem residuePoint_bijOn {δ : K} (hδ : δ ^ 2 = (discr K : K))
    {q : 𝓞 K} (hq : q ≠ 0) :
    Set.BijOn (residuePoint δ (q := q)) (reducedResidues q) (primitive (principal q)) := by
  refine ⟨?_, (residuePoint_injective hδ hq).injOn, ?_⟩
  · exact fun r hr => mem_primitive.mpr
      ((residuePoint_primitive hδ hq r).mpr ((mem_reducedResidues hq r).mp hr))
  · intro α hα
    have he := mem_primitive.mp hα
    obtain ⟨r,rfl⟩ := residuePoint_onto hδ hq (α := α) (by rw [he]; exact mem_principal.mpr dvd_rfl)
    exact ⟨r, (mem_reducedResidues hq r).mpr ((residuePoint_primitive hδ hq r).mp he), rfl⟩

theorem sum_reducedResidues {δ : K} (hδ : δ ^ 2 = (discr K : K))
    {q : 𝓞 K} (hq : q ≠ 0) (f : Freq K → ℝ) :
    (∑ r ∈ reducedResidues q, f (residuePoint δ r)) =
      ∑ α ∈ primitive (principal q), f α := by
  obtain ⟨hm,hi,hs⟩ := residuePoint_bijOn hδ hq
  exact Finset.sum_bij (fun r _ => residuePoint δ r) hm
    (fun _ ha _ hb => hi ha hb)
    (fun _ ha => by obtain ⟨r,hr,he⟩ := hs ha; exact ⟨r,hr,he⟩) (fun _ _ => rfl)

/-- The element character uses the trace of the argument divided by the
chosen square root of the field discriminant. -/
def elementTransform (δ : K) (s : Finset (𝓞 K)) (c : 𝓞 K → ℂ)
    {q : 𝓞 K} (r : Residue q) : ℂ :=
  ∑ n ∈ s, c n * phase (Algebra.trace ℚ K (((n : K) * representative r / q) / δ))

omit [Algebra.IsQuadraticExtension ℚ K] in
theorem elementTransform_eq (δ : K) (s : Finset (𝓞 K)) (c : 𝓞 K → ℂ)
    {q : 𝓞 K} (r : Residue q) :
    elementTransform δ s c r = transform s c (residuePoint δ r) := by
  unfold elementTransform transform residuePoint
  apply Finset.sum_congr rfl
  intro n _
  rw [character_project, show (n : K) * representative r / q / δ =
      (representative r : K) / (δ * q) * n by simp only [div_eq_mul_inv, mul_inv]; ring]

theorem element_power_sum {δ : K} (hδ : δ ^ 2 = (discr K : K))
    {q : 𝓞 K} (hq : q ≠ 0) (h : ℕ) (s : Finset (𝓞 K)) (c : 𝓞 K → ℂ) :
    (∑ r ∈ reducedResidues (q ^ h), ‖elementTransform δ s c r‖ ^ 2) =
      ∑ α ∈ primitive (principal q ^ h), ‖transform s c α‖ ^ 2 := by
  simp_rw [elementTransform_eq, ← principal_pow]
  exact sum_reducedResidues hδ (pow_ne_zero h hq) (fun α => ‖transform s c α‖ ^ 2)

end IdealSieve
