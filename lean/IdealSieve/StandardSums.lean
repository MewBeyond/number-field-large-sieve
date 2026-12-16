import IdealSieve.Standard

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve
namespace Standard

variable {K : Type*} [Field K] [NumberField K]

/-! ## Arbitrary lifts, exponential sums and their energy -/

def wave (x : K) (n : 𝓞 K) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Algebra.trace ℚ K ((n : K) * x) : ℂ))

def integralSum (W : Set (𝓞 K)) (c : 𝓞 K → ℂ) (x : K) :=
  ∑ᶠ n ∈ W, c n * wave x n

def squareSum (W : Set (𝓞 K)) (c : 𝓞 K → ℂ) :=
  ∑ᶠ n ∈ W, ‖c n‖ ^ 2

def sampled (S : Set (Point K)) (W : Set (𝓞 K)) (c : 𝓞 K → ℂ) (ρ : Point K → K) :=
  ∑ᶠ α ∈ S, ‖integralSum W c (ρ α)‖ ^ 2

theorem wave_project (x : K) (n : 𝓞 K) : wave x n = character (project x) n := by
  rw [wave, character_project, phase, Complex.ofReal_ratCast, mul_comm (n : K), mul_comm]

theorem integralSum_eq {x : K} {α : Point K} (hx : Submodule.Quotient.mk x = α)
    (s : Finset (𝓞 K)) (c : 𝓞 K → ℂ) :
    integralSum (s : Set _) c x = transform s c α := by
  rw [integralSum, finsum_mem_coe_finset]
  exact Finset.sum_congr rfl (fun n _ => congrArg (c n * ·)
    ((wave_project x n).trans (congrArg (fun y => character y n) (show project x = α from hx))))

omit [NumberField K] in
theorem squareSum_eq (s : Finset (𝓞 K)) (c : 𝓞 K → ℂ) :
    squareSum (s : Set _) c = energy s c :=
  finsum_mem_coe_finset _ _

theorem sampled_eq (ρ : Point K → K) (hρ : ∀ α, Submodule.Quotient.mk (ρ α) = α)
    (t : Finset (Freq K)) (s : Finset (𝓞 K)) (c : 𝓞 K → ℂ) :
    sampled (t : Set (Freq K)) (s : Set (𝓞 K)) c ρ = ∑ α ∈ t, ‖transform s c α‖ ^ 2 := by
  have ht (α : Freq K) : integralSum (s : Set _) c (ρ α) = transform s c α :=
    integralSum_eq (hρ α) s c
  apply (finsum_mem_coe_finset (fun α : Freq K => ‖integralSum ↑s c (ρ α)‖ ^ 2) t).trans
  exact Finset.sum_congr rfl fun α _ => by rw [ht]

end Standard

end IdealSieve
