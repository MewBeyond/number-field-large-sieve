import IdealSieve.Coordinates
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Rational torus and a bounded section -/

abbrev CircleQ := AddCircle (1 : ℚ)

theorem project_eq_iff_circle {x y : K} :
    project x = project y ↔ (fun i => (coords K x i : CircleQ)) =
      (fun i => (coords K y i : CircleQ)) := by
  rw [project_eq_iff_coords, funext_iff]
  apply forall_congr'
  intro i
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp

def circleMap (α : Freq K) : Index K → CircleQ :=
  fun i => (coords K (lift α) i : CircleQ)

theorem circleMap_project (x : K) :
    circleMap (project x) = fun i => (coords K x i : CircleQ) :=
  project_eq_iff_circle.mp (project_lift _)

theorem circleMap_inj : Function.Injective (circleMap (K := K)) := by
  intro a b h
  have he : project (lift a) = project (lift b) := project_eq_iff_circle.mpr h
  simpa only [project_lift] using he

theorem circleMap_onto : Function.Surjective (circleMap (K := K)) := by
  intro f
  have hs : Function.Surjective (fun x : ℚ => (x : CircleQ)) :=
    QuotientAddGroup.mk_surjective
  choose g hg using fun i => hs (f i)
  refine ⟨project ((coords K).symm g), ?_⟩
  rw [circleMap_project, LinearEquiv.apply_symm_apply]
  exact funext hg

/-- The quotient by the trace-dual lattice is the rational torus. -/
def traceEquiv (K : Type*) [Field K] [NumberField K] :
    Freq K ≃+ (Index K → CircleQ) where
  toEquiv := Equiv.ofBijective circleMap ⟨circleMap_inj, circleMap_onto⟩
  map_add' := by
    intro a b
    change circleMap (a + b) = circleMap a + circleMap b
    obtain ⟨x,rfl⟩ := project_surjective a
    obtain ⟨y,rfl⟩ := project_surjective b
    rw [← map_add, circleMap_project, circleMap_project, circleMap_project, map_add]
    funext i
    exact AddCircle.coe_add _ _ _

theorem traceEquiv_project (x : K) (i : Index K) :
    traceEquiv K (project x) i = (Algebra.trace ℚ K (x * integralBasis K i) : CircleQ) := by
  rw [← coords_apply]
  exact congrFun (circleMap_project x) i

/-- A section of the quotient with trace coordinates in the unit cube. -/
def reduced (α : Freq K) :=
  (coords K).symm fun i => Int.fract (coords K (lift α) i)

theorem coords_reduced (α : Freq K) (i : Index K) :
    coords K (reduced α) i = Int.fract (coords K (lift α) i) := by
  rw [reduced, LinearEquiv.apply_symm_apply]

@[simp] theorem project_reduced (α : Freq K) : project (reduced α) = α := by
  apply Eq.trans _ (project_lift α)
  apply project_eq_iff_coords.mpr
  intro i
  refine ⟨-⌊coords K (lift α) i⌋, ?_⟩
  rw [coords_reduced, Int.fract, Int.cast_neg]
  ring

def point (α : Freq K) (i : Index K) : ℝ := coords K (reduced α) i

theorem point_mem (α : Freq K) (i : Index K) : point α i ∈ Set.Ico (0 : ℝ) 1 := by
  unfold point
  rw [coords_reduced]
  exact ⟨Rat.cast_nonneg.mpr (Int.fract_nonneg _), by exact_mod_cast Int.fract_lt_one _⟩

theorem point_injective : Function.Injective (point (K := K)) := by
  intro a b h
  have he : reduced a = reduced b :=
    (coords K).injective (funext fun i => Rat.cast_injective (congrFun h i))
  exact (project_reduced a).symm.trans ((congrArg project he).trans (project_reduced b))

end IdealSieve
