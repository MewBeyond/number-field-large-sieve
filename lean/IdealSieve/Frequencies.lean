import IdealSieve.Cluster
import Mathlib.RingTheory.DedekindDomain.Different

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## The trace dual and the annihilator of a frequency -/

/-- The trace-dual fractional ideal of the integer ring. -/
def codifferent (K : Type*) [Field K] [NumberField K] : Fr K :=
  FractionalIdeal.dual ℤ ℚ 1

theorem integer_le_codifferent : (1 : Fr K) ≤ codifferent K :=
  FractionalIdeal.one_le_dual_one ℤ ℚ

theorem mem_codifferent {x : K} :
    x ∈ codifferent K ↔ ∀ a : 𝓞 K, ∃ m : ℤ, (m : ℚ) = Algebra.trace ℚ K (x * a) := by
  rw [codifferent, FractionalIdeal.mem_dual (one_ne_zero (α := Fr K))]
  constructor
  · intro h a
    obtain ⟨m,hm⟩ := h (a : K) ((FractionalIdeal.mem_one_iff _).mpr ⟨a,rfl⟩)
    exact ⟨m,hm⟩
  · intro h y hy
    obtain ⟨a,rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hy
    obtain ⟨m,hm⟩ := h a
    exact ⟨m,hm⟩

abbrev traceLattice (K : Type*) [Field K] [NumberField K] : Submodule (𝓞 K) K :=
  codifferent K

/-- Finite-order additive frequencies. -/
abbrev Freq (K : Type*) [Field K] [NumberField K] := K ⧸ traceLattice K

def project : K →ₗ[𝓞 K] Freq K := (traceLattice K).mkQ

theorem project_surjective : Function.Surjective (project (K := K)) :=
  Submodule.Quotient.mk_surjective _

theorem project_eq_zero {x : K} : project x = 0 ↔ x ∈ codifferent K :=
  Submodule.Quotient.mk_eq_zero _

theorem project_eq {x y : K} : project x = project y ↔ x - y ∈ codifferent K :=
  Submodule.Quotient.eq _

/-- An arbitrary lift, used only for expressions independent of this choice. -/
def lift (α : Freq K) : K := (project_surjective α).choose

@[simp] theorem project_lift (α : Freq K) : project (lift α) = α :=
  (project_surjective α).choose_spec

/-- The ideal annihilating the class, so the definition is independent of any lift. -/
def conductor (α : Freq K) : Ideal (𝓞 K) :=
  LinearMap.ker (LinearMap.toSpanSingleton (𝓞 K) (Freq K) α)

theorem mem_conductor {α : Freq K} {b : 𝓞 K} : b ∈ conductor α ↔ b • α = 0 := by
  rw [conductor, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]

theorem conductor_project (x : K) : conductor (project x) = multipliers x (codifferent K) := by
  ext b
  rw [mem_conductor, ← map_smul, project_eq_zero, mem_multipliers, Algebra.smul_def, mul_comm]

theorem mem_conductor_project {x : K} {b : 𝓞 K} :
    b ∈ conductor (project x) ↔ x * b ∈ codifferent K := by
  rw [conductor_project, mem_multipliers]

theorem conductor_dvd_den (x : K) : conductor (project x) ∣ den x := by
  rw [Ideal.dvd_iff_le]
  exact fun _ hb => mem_conductor_project.mpr (integer_le_codifferent (mem_multipliers.mp hb))

theorem conductor_ne_zero (α : Freq K) : conductor α ≠ 0 := by
  obtain ⟨x,rfl⟩ := project_surjective α
  exact ne_zero_of_dvd_ne_zero (den_ne_zero x) (conductor_dvd_den x)

theorem conductor_eq_one_iff (α : Freq K) : conductor α = 1 ↔ α = 0 := by
  rw [Ideal.one_eq_top, Ideal.eq_top_iff_one, mem_conductor, one_smul]

/-- A single positive rational integer clears the entire trace-dual lattice. -/
theorem exists_scale (K : Type*) [Field K] [NumberField K] :
    ∃ η : ℕ, 0 < η ∧ ∀ u ∈ codifferent K, (η : K) * u ∈ (1 : Fr K) := by
  obtain ⟨b,hb,hm⟩ := (codifferent K).isFractional
  let I := Ideal.span ({b} : Set (𝓞 K))
  have hi : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (nonZeroDivisors.ne_zero hb)
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi)
  refine ⟨I.absNorm, hn, ?_⟩
  intro u hu
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I)
  have ha' : (I.absNorm : K) = algebraMap (𝓞 K) K b * algebraMap (𝓞 K) K a := by
    simpa only [map_mul, map_natCast] using congrArg (algebraMap (𝓞 K) K) ha
  obtain ⟨z,hz⟩ := hm u hu
  refine (FractionalIdeal.mem_one_iff _).mpr ⟨z * a, ?_⟩
  rw [map_mul, hz, Algebra.smul_def, ha']
  ring

theorem scaled_budget {η : ℕ} (hη : ∀ u ∈ codifferent K, (η : K) * u ∈ (1 : Fr K))
    {x : K} {B A : ℝ} (hx : Budget B A (conductor (project x))) :
    Budget B A (den ((η : K) * x)) := by
  refine hx.of_dvd ?_ (conductor_ne_zero _)
  rw [Ideal.dvd_iff_le]
  intro b hb
  rw [den, mem_multipliers, mul_assoc]
  exact hη _ (mem_conductor_project.mp hb)

end IdealSieve
