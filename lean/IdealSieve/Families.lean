import IdealSieve.Local
import IdealSieve.Sampling

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Finite sets of characters and integers -/

theorem bounded_conductor_finite (K : Type*) [Field K] [NumberField K] (B : ℝ) :
    {α : Freq K | mass (conductor α) ≤ B}.Finite := by
  obtain ⟨η,hη,hclear⟩ := exists_scale K
  let f (α : Freq K) := (η : K) * reduced α
  have hinj : Function.Injective f := by
    intro α β h
    have he : reduced α = reduced β := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hη.ne') h
    exact (project_reduced α).symm.trans ((congrArg project he).trans (project_reduced β))
  apply (bounded_den_finite K B (η * frame K)).of_injOn (f := f) _ hinj.injOn
  intro α hα
  have hb := Budget.rectangle (show mass (conductor α) ≤ B from hα)
    (le_refl (supportMass (conductor α)))
  have hb' := scaled_budget hclear (x := reduced α) (by rw [project_reduced]; exact hb)
  refine ⟨hb'.1, ?_⟩
  intro v
  unfold f
  rw [place_mul, place_nat]
  exact mul_le_mul_of_nonneg_left (arch_reduced _ _) (Nat.cast_nonneg _)

def family (K : Type*) [Field K] [NumberField K] (B R : ℝ) : Finset (Freq K) :=
  (bounded_conductor_finite K B).toFinset.filter fun α => supportMass (conductor α) ≤ R

@[simp] theorem mem_family {α : Freq K} {B R : ℝ} :
    α ∈ family K B R ↔ Allowed B R α := by
  rw [family, Finset.mem_filter, Set.Finite.mem_toFinset]
  rfl

def hits (θ : Centre K) (B R r : ℝ) : Finset (Freq K) :=
  (family K B R).filter fun α => Hits α θ r

@[simp] theorem mem_hits {θ : Centre K} {α : Freq K} {B R r : ℝ} :
    α ∈ hits θ B R r ↔ Allowed B R α ∧ Hits α θ r := by
  rw [hits, Finset.mem_filter, mem_family]

theorem critical_balls (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, ∀ {B R : ℝ}, 2 ≤ B → 1 ≤ R → ∀ θ : Centre K,
      (hits θ B R (1 / radius K (B ^ (1 + ε) * R))).card ≤ M := by
  obtain ⟨M,hM⟩ := local_count jr he
  exact ⟨M, fun {_ _} hb hr θ =>
    hM hb hr θ _ (fun _ ha => (mem_hits.mp ha).1) (fun _ ha => (mem_hits.mp ha).2)⟩

theorem bounded_integer_finite (K : Type*) [Field K] [NumberField K] (B : ℝ) :
    {n : 𝓞 K | ∀ v : InfinitePlace K, v (n : K) ≤ B}.Finite := by
  apply (Embeddings.finite_of_norm_le K ℂ B).of_injOn
    (f := algebraMap (𝓞 K) K) _ (IsFractionRing.injective _ _).injOn
  intro n hn
  exact ⟨RingOfIntegers.isIntegral_coe n, fun σ => hn (InfinitePlace.mk σ)⟩

theorem box_finite (w : Centre K) (N : ℝ) :
    {n : 𝓞 K | Inside (n : K) w (radius K N)}.Finite := by
  apply (bounded_integer_finite K (radius K N + ∑ v, ‖w v‖)).subset
  intro n hn v
  rw [← v.norm_embedding_eq]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (hn v) (Finset.single_le_sum (f := fun v => ‖w v‖)
      (fun v _ => norm_nonneg _) (Finset.mem_univ v)))

def box (w : Centre K) (N : ℝ) := (box_finite w N).toFinset

@[simp] theorem mem_box {w : Centre K} {N : ℝ} {n : 𝓞 K} :
    n ∈ box w N ↔ Inside (n : K) w (radius K N) :=
  (box_finite w N).mem_toFinset

def character (α : Freq K) (n : 𝓞 K) :=
  phase (Algebra.trace ℚ K (lift α * n))

theorem phase_equiv {x y : K} (he : project x = project y) (n : 𝓞 K) :
    phase (Algebra.trace ℚ K (x * n)) = phase (Algebra.trace ℚ K (y * n)) := by
  obtain ⟨m,hm⟩ := mem_codifferent.mp (project_eq.mp he) n
  rw [sub_mul, map_sub] at hm
  have h : (Algebra.trace ℚ K (x * n) : ℝ) = m + (Algebra.trace ℚ K (y * n) : ℝ) := by
    rw [← eq_sub_iff_add_eq.mp hm]
    push_cast
    rfl
  rw [h, phase_add, phase_int, one_mul]

theorem character_project (x : K) (n : 𝓞 K) :
    character (project x) n = phase (Algebra.trace ℚ K (x * n)) :=
  phase_equiv (project_lift _) n

@[simp] theorem character_zero (n : 𝓞 K) : character (0 : Freq K) n = 1 := by
  simpa using character_project (0 : K) n

def transform (s : Finset (𝓞 K)) (c : 𝓞 K → ℂ) (α : Freq K) : ℂ :=
  ∑ n ∈ s, c n * character α n

def energy (s : Finset (𝓞 K)) (c : 𝓞 K → ℂ) : ℝ := ∑ n ∈ s, ‖c n‖ ^ 2

omit [NumberField K] in
theorem energy_nonneg (s : Finset (𝓞 K)) (c : 𝓞 K → ℂ) : 0 ≤ energy s c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end IdealSieve
