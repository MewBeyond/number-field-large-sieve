import IdealSieve.Coordinates
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.FinCases
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## The square root of the discriminant from an arbitrary integral basis -/

variable [Algebra.IsQuadraticExtension ℚ K]

theorem quadratic_index (K : Type*) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] :
    ∃ i j : Index K, i ≠ j ∧ ∀ k, k = i ∨ k = j := by
  have h : Nat.card (Index K) = 2 := by
    rw [Nat.card_eq_fintype_card, card_index, deg, Algebra.IsQuadraticExtension.finrank_eq_two]
  obtain ⟨i,j,hij,h⟩ := Nat.card_eq_two_iff.mp h
  exact ⟨i,j,hij,fun k => show k ∈ ({i,j} : Set (Index K)) by rw [h]; trivial⟩

theorem quadratic_trace (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] :
    ∃ σ : K ≃ₐ[ℚ] K, ∀ x : K, algebraMap ℚ K (Algebra.trace ℚ K x) = x + σ x := by
  have h : Nat.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  obtain ⟨σ,hσ,hu⟩ := (Nat.card_eq_two_iff' 1).mp h
  refine ⟨σ, fun x => ?_⟩
  rw [trace_eq_sum_automorphisms, Fintype.sum_eq_add 1 σ hσ.symm]
  · rfl
  · exact fun τ hτ => (hτ.2 (hu τ hτ.1)).elim

def wedge (σ : K ≃ₐ[ℚ] K) (i j : Index K) : K :=
  integralBasis K i * σ (integralBasis K j) - integralBasis K j * σ (integralBasis K i)

omit [Algebra.IsQuadraticExtension ℚ K] in
theorem wedge_square (σ : K ≃ₐ[ℚ] K)
    (ht : ∀ x : K, algebraMap ℚ K (Algebra.trace ℚ K x) = x + σ x)
    {i j : Index K} (hij : i ≠ j) (hall : ∀ k, k = i ∨ k = j) :
    wedge σ i j ^ 2 = (discr K : K) := by
  let f : Fin 2 → Index K := ![i,j]
  have h₁ : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm hij]
  have h₂ : Function.Surjective f := by
    intro k
    rcases hall k with rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  let e := Equiv.ofBijective f ⟨h₁,h₂⟩
  have hd : Algebra.discr ℚ ((integralBasis K) ∘ f) = (discr K : ℚ) :=
    (Algebra.discr_reindex ℚ (integralBasis K) e.symm).trans (coe_discr K).symm
  rw [Algebra.discr_def, Matrix.det_fin_two] at hd
  have he := congrArg (algebraMap ℚ K) hd
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Function.comp_apply, map_sub,
    map_mul, ht, map_intCast] at he
  rw [← he]
  simp only [wedge, f, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem exists_sqrt_discr (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] :
    ∃ δ : K, δ ^ 2 = (discr K : K) := by
  obtain ⟨σ,ht⟩ := quadratic_trace K
  obtain ⟨i,j,hij,hall⟩ := quadratic_index K
  exact ⟨wedge σ i j, wedge_square σ ht hij hall⟩

omit [Algebra.IsQuadraticExtension ℚ K] in
theorem sqrt_discr_ne_zero {δ : K} (hδ : δ ^ 2 = (discr K : K)) : δ ≠ 0 := by
  intro hz
  have hd : (discr K : K) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
  exact hd (by rw [← hδ, hz, zero_pow (by decide : 2 ≠ 0)])

omit [Algebra.IsQuadraticExtension ℚ K] in
theorem wedge_trace (σ : K ≃ₐ[ℚ] K)
    (ht : ∀ x : K, algebraMap ℚ K (Algebra.trace ℚ K x) = x + σ x)
    (i j : Index K) (x : K) :
    σ.symm (wedge σ i j * x) =
      coords K x i • integralBasis K j - coords K x j • integralBasis K i := by
  apply σ.injective
  rw [AlgEquiv.apply_symm_apply, map_sub, coords_apply, coords_apply,
    Algebra.smul_def, Algebra.smul_def, map_mul σ, map_mul σ, σ.commutes, σ.commutes, ht, ht,
    map_mul, map_mul, wedge]
  ring

end IdealSieve
