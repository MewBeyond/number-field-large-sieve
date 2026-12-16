import IdealSieve.StandardSums
import IdealSieve.Rectangles

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve
namespace Standard

variable {K : Type*} [Field K] [NumberField K]

/-! ## Ideals, full ideals, exact conductors and unequal radii -/

def roots (K : Type*) [Field K] [NumberField K] (Q : ℝ) : Set (Ideal (𝓞 K)) :=
  {I | I ≠ ⊥ ∧ (I.absNorm : ℝ) ≤ Q}

def fibre (I : Ideal (𝓞 K)) : Set (Point K) := {α | annihilator α = I}

def thick (K : Type*) [Field K] [NumberField K] (h : ℕ) (B : ℝ) : Set (Point K) :=
  {α | ((annihilator α).absNorm : ℝ) ≤ B ∧
    ∀ p : Ideal (𝓞 K), p ≠ ⊥ → p.IsPrime → annihilator α ≤ p → annihilator α ≤ p ^ h}

def iterated (h : ℕ) (Q : ℝ) (W : Set (𝓞 K)) (c : 𝓞 K → ℂ) (ρ : Point K → K) :=
  ∑ᶠ I ∈ roots K Q, sampled (fibre (I ^ h)) W c ρ

def rectangle (w : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ) : Set (𝓞 K) :=
  {n | ∀ v : InfinitePlace K, ‖v.embedding (n : K) - w v‖ ≤ r v}

theorem roots_eq (K : Type*) [Field K] [NumberField K] (Q : ℝ) :
    roots K Q = (ideals K Q : Set (Ideal (𝓞 K))) := by
  ext I
  exact mem_ideals.symm

theorem fibre_eq (I : Ideal (𝓞 K)) : fibre I = (primitive I : Set (Freq K)) := by
  ext α
  change annihilator α = I ↔ _
  rw [annihilator_eq]
  exact mem_primitive.symm

theorem thick_eq (K : Type*) [Field K] [NumberField K] (h : ℕ) (B : ℝ) :
    thick K h B = (fullFamily K h B : Set (Freq K)) := by
  ext α
  apply Iff.trans _ (mem_fullFamily (α := α) (h := h) (B := B)).symm
  simp only [thick, Set.mem_setOf_eq, annihilator_eq, Full, Ideal.dvd_iff_le]
  rfl

theorem rectangle_eq (w : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ) :
    rectangle w r = (rect w r : Set (𝓞 K)) := by
  ext n
  exact mem_rect.symm

theorem iterated_eq (ρ : Point K → K) (hρ : ∀ α, Submodule.Quotient.mk (ρ α) = α)
    (h : ℕ) (Q : ℝ) (s : Finset (𝓞 K)) (c : 𝓞 K → ℂ) :
    iterated h Q ↑s c ρ =
      ∑ I ∈ ideals K Q, ∑ α ∈ primitive (I ^ h), ‖transform s c α‖ ^ 2 := by
  rw [iterated, roots_eq, finsum_mem_coe_finset]
  apply Finset.sum_congr rfl
  intro I _
  rw [fibre_eq]
  exact sampled_eq ρ hρ _ _ _

theorem standard_finiteness (K : Type*) [Field K] [NumberField K] (h : ℕ) (Q B : ℝ) :
    (roots K Q).Finite ∧ (∀ I : Ideal (𝓞 K), (fibre I).Finite) ∧ (thick K h B).Finite ∧
      ∀ (w : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ), (rectangle w r).Finite := by
  rw [roots_eq, thick_eq]
  refine ⟨Finset.finite_toSet _,fun I => ?_,Finset.finite_toSet _,fun w r => ?_⟩
  · rw [fibre_eq]
    exact Finset.finite_toSet _
  · rw [rectangle_eq]
    exact Finset.finite_toSet _

end Standard

end IdealSieve
