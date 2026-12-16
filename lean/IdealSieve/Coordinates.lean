import IdealSieve.Frequencies

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Integral and trace-dual coordinates -/

abbrev Index (K : Type*) [Field K] [NumberField K] := Module.Free.ChooseBasisIndex ℤ (𝓞 K)

theorem card_index (K : Type*) [Field K] [NumberField K] :
    Fintype.card (Index K) = deg K :=
  (Module.finrank_eq_card_basis (integralBasis K)).symm

def dual (K : Type*) [Field K] [NumberField K] : Module.Basis (Index K) ℚ K :=
  (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) (integralBasis K)

def coords (K : Type*) [Field K] [NumberField K] : K ≃ₗ[ℚ] (Index K → ℚ) :=
  (dual K).equivFun

def integralCoords (K : Type*) [Field K] [NumberField K] :
    𝓞 K ≃ₗ[ℤ] (Index K → ℤ) := (RingOfIntegers.basis K).equivFun

theorem coords_apply (x : K) (i : Index K) :
    coords K x i = Algebra.trace ℚ K (x * integralBasis K i) := by
  rw [coords, Module.Basis.equivFun_apply, dual,
    LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]

theorem coords_reconstruct (x : K) : ∑ i, coords K x i • dual K i = x := by
  rw [coords, Module.Basis.equivFun_apply, Module.Basis.sum_repr]

theorem integralCoords_cast (n : 𝓞 K) (i : Index K) :
    (integralBasis K).repr (n : K) i = (integralCoords K n i : ℚ) := by
  rw [RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply, integralCoords,
    Module.Basis.equivFun_apply]
  rfl

theorem trace_dot (x : K) (n : 𝓞 K) :
    Algebra.trace ℚ K (x * n) = ∑ i, (integralCoords K n i : ℚ) * coords K x i := by
  rw [← Algebra.traceForm_apply, ← (integralBasis K).sum_repr (n : K), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, integralCoords_cast, coords_apply, Algebra.traceForm_apply]

theorem integralCoords_trace (n : 𝓞 K) (i : Index K) :
    (integralCoords K n i : ℚ) = Algebra.trace ℚ K (dual K i * n) := by
  have he (j : Index K) : coords K (dual K i) j = if j = i then 1 else 0 := by
    rw [coords_apply, ← Algebra.traceForm_apply, dual,
      LinearMap.BilinForm.apply_dualBasis_left]
  rw [trace_dot]
  simp [he]

theorem integralCoords_reconstruct (n : 𝓞 K) :
    ∑ i, (integralCoords K n i : ℚ) • integralBasis K i = (n : K) := by
  simp_rw [← integralCoords_cast]
  exact (integralBasis K).sum_repr _

theorem mem_codifferent_iff_coords {x : K} :
    x ∈ codifferent K ↔ ∀ i, ∃ m : ℤ, (m : ℚ) = coords K x i := by
  rw [mem_codifferent]
  constructor
  · intro h i
    rw [coords_apply, integralBasis_apply]
    exact h _
  · intro h n
    choose m hm using h
    refine ⟨∑ i, integralCoords K n i * m i, ?_⟩
    rw [trace_dot, Int.cast_sum]
    simp_rw [Int.cast_mul, hm]

theorem project_eq_iff_coords {x y : K} :
    project x = project y ↔ ∀ i, ∃ m : ℤ, (m : ℚ) = coords K x i - coords K y i := by
  simp only [project_eq, mem_codifferent_iff_coords, map_sub, Pi.sub_apply]

end IdealSieve
