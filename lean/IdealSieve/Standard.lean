import IdealSieve.Hypothesis

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve
namespace Standard

variable {K : Type*} [Field K] [NumberField K]

/-! ## Set-theoretic conventions using the standard trace dual -/

abbrev Point (K : Type*) [Field K] [NumberField K] :=
  K ⧸ ((FractionalIdeal.dual ℤ ℚ
    (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) : Submodule (𝓞 K) K)

def annihilator (α : Point K) : Ideal (𝓞 K) where
  carrier := {b | b • α = 0}
  zero_mem' := zero_smul _ _
  add_mem' := by
    intro a b ha hb
    exact (add_smul a b α).trans ((congrArg₂ (· + ·) ha hb).trans (add_zero _))
  smul_mem' := by
    intro a b hb
    change (a * b) • α = 0
    rw [mul_smul, (show b • α = 0 from hb), smul_zero]

theorem annihilator_eq (α : Point K) : annihilator α = conductor α := by
  ext b
  exact mem_conductor.symm

theorem trace_test {α : Point K} {x : K} (hx : Submodule.Quotient.mk x = α) (b : 𝓞 K) :
    b ∈ annihilator α ↔
      ∀ n : 𝓞 K, ∃ m : ℤ, (m : ℚ) = Algebra.trace ℚ K (x * b * n) := by
  rw [annihilator_eq, ← hx]
  exact mem_conductor_project.trans mem_codifferent

def spectrum (K : Type*) [Field K] [NumberField K] (B R : ℝ) : Set (Point K) :=
  {α | ((annihilator α).absNorm : ℝ) ≤ B ∧
    ((annihilator α).radical.absNorm : ℝ) ≤ R}

def near (θ : InfinitePlace K → ℂ) (B R ε : ℝ) : Set (Point K) :=
  {α ∈ spectrum K B R | ∃ x : K, Submodule.Quotient.mk x = α ∧
    ∀ v : InfinitePlace K, ‖v.embedding x - θ v‖ ≤
      (B ^ (1 + ε) * R) ^ (-1 / (Module.finrank ℚ K : ℝ))}

def window (w : InfinitePlace K → ℂ) (N : ℝ) : Set (𝓞 K) :=
  {n | ∀ v : InfinitePlace K, ‖v.embedding (n : K) - w v‖ ≤
    N ^ (1 / (Module.finrank ℚ K : ℝ))}

theorem spectrum_eq (K : Type*) [Field K] [NumberField K] (B R : ℝ) :
    spectrum K B R = (family K B R : Set (Freq K)) := by
  ext α
  simp only [spectrum, Set.mem_setOf_eq, annihilator_eq, ideal_radical (conductor_ne_zero α),
    Finset.mem_coe]
  exact mem_family.symm

theorem window_eq (w : InfinitePlace K → ℂ) (N : ℝ) :
    window w N = ↑(box w N) := by
  ext n
  simp only [window, one_div, Set.mem_setOf_eq, Finset.mem_coe, mem_box]
  rfl

theorem near_eq (θ : InfinitePlace K → ℂ) {B R : ℝ} (hb : 2 ≤ B) (hr : 1 ≤ R) (ε : ℝ) :
    near θ B R ε =
      (hits θ B R (1 / radius K (B ^ (1 + ε) * R)) : Set (Freq K)) := by
  have hx : 0 ≤ B ^ (1 + ε) * R := mul_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
  ext α
  simp only [near, spectrum_eq, Set.mem_setOf_eq, Finset.mem_coe,
    neg_div, Real.rpow_neg hx, one_div]
  exact (and_congr (mem_family (α := α) (B := B) (R := R)) Iff.rfl).trans mem_hits.symm

theorem spectrum_finite (K : Type*) [Field K] [NumberField K] (B R : ℝ) :
    (spectrum K B R).Finite :=
  (spectrum_eq K B R).symm ▸ (family K B R).finite_toSet

theorem near_finite (θ : InfinitePlace K → ℂ) (B R ε : ℝ) : (near θ B R ε).Finite :=
  (spectrum_finite K B R).subset (fun _ h => h.1)

theorem window_finite (w : InfinitePlace K → ℂ) (N : ℝ) : (window w N).Finite :=
  (window_eq w N).symm ▸ (box w N).finite_toSet

end Standard

end IdealSieve
