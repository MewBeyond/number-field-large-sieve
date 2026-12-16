import IdealSieve.Residue

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Primitive residues and exact principal conductors -/

theorem integral_fraction_iff {q : 𝓞 K} (hq : q ≠ 0) (r : 𝓞 K) :
    IsIntegral ℤ ((r : K) / q) ↔ q ∣ r := by
  rw [IsIntegralClosure.isIntegral_iff (A := 𝓞 K)]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a, (IsFractionRing.injective (𝓞 K) K) ?_⟩
    rw [map_mul, ha, mul_div_cancel₀ _ (coe_nonzero hq)]
  · rintro ⟨a,rfl⟩
    use a
    rw [RingOfIntegers.coe_eq_algebraMap, map_mul,
      mul_div_cancel_left₀ _ (coe_nonzero hq)]

variable [Algebra.IsQuadraticExtension ℚ K]

def residuePoint (δ : K) {q : 𝓞 K} (r : Residue q) : Freq K :=
  project ((representative r : K) / (δ * q))

theorem principal_project_zero {δ : K} (hδ : δ ^ 2 = (discr K : K))
    {q : 𝓞 K} (hq : q ≠ 0) (r : 𝓞 K) :
    project ((r : K) / (δ * q)) = 0 ↔ r ∈ principal q := by
  have hd := sqrt_discr_ne_zero hδ
  have hp := coe_nonzero hq
  rw [project_eq_zero, quadratic_codifferent hδ,
    show δ * ((r : K) / (δ * q)) = (r : K) / q by field_simp, integral_fraction_iff hq,
    mem_principal]

theorem principal_project_eq {δ : K} (hδ : δ ^ 2 = (discr K : K))
    {q : 𝓞 K} (hq : q ≠ 0) (a b : 𝓞 K) :
    project ((a : K) / (δ * q)) = project ((b : K) / (δ * q)) ↔
      Ideal.Quotient.mk (principal q) a = Ideal.Quotient.mk (principal q) b := by
  rw [← sub_eq_zero, ← map_sub, ← sub_div, Ideal.Quotient.mk_eq_mk_iff_sub_mem,
    ← principal_project_zero hδ hq (a - b)]
  rfl

theorem residuePoint_mk {δ : K} (hδ : δ ^ 2 = (discr K : K))
    {q : 𝓞 K} (hq : q ≠ 0) (r : 𝓞 K) :
    residuePoint δ (Ideal.Quotient.mk (principal q) r) = project ((r : K) / (δ * q)) :=
  (principal_project_eq hδ hq _ _).mpr (mk_representative _)

theorem residuePoint_injective {δ : K} (hδ : δ ^ 2 = (discr K : K))
    {q : 𝓞 K} (hq : q ≠ 0) :
    Function.Injective (residuePoint δ (q := q)) := by
  intro r s h
  simpa only [mk_representative] using (principal_project_eq hδ hq _ _).mp h

theorem residuePoint_ann {δ : K} (hδ : δ ^ 2 = (discr K : K))
    {q : 𝓞 K} (hq : q ≠ 0) (r : Residue q) (b : 𝓞 K) :
    b ∈ conductor (residuePoint δ r) ↔ Ideal.Quotient.mk (principal q) b * r = 0 := by
  rw [residuePoint, mem_conductor, ← map_smul, Algebra.smul_def, ← mul_div_assoc,
    ← RingOfIntegers.coe_eq_algebraMap]
  change project (((b * representative r : 𝓞 K) : K) / (δ * q)) = 0 ↔ _
  rw [principal_project_zero hδ hq, ← Ideal.Quotient.eq_zero_iff_mem, map_mul,
    mk_representative]

theorem residuePoint_primitive {δ : K} (hδ : δ ^ 2 = (discr K : K))
    {q : 𝓞 K} (hq : q ≠ 0) (r : Residue q) :
    conductor (residuePoint δ r) = principal q ↔ IsUnit r := by
  constructor
  · intro he
    letI : Finite (Residue q) := finite_residue hq
    apply isUnit_iff_exists_inv'.mpr
    apply Finite.surjective_of_injective (f := fun t => t * r) _ 1
    intro u v huv
    change u * r = v * r at huv
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u - v)
    have hx := (residuePoint_ann hδ hq r a).mpr (by rw [ha, sub_mul, huv, sub_self])
    rw [he] at hx
    exact sub_eq_zero.mp (ha.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hx))
  · intro hr
    ext b
    rw [residuePoint_ann hδ hq, ← Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h => hr.mul_right_cancel (h.trans (zero_mul r).symm),
      fun h => by rw [h, zero_mul]⟩

end IdealSieve
