import IdealSieve.Metric

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Critical balls in the quotient -/

/-- Complex coordinates indexed by infinite places. At real places the embedded
points are real. Allowing a complex centre there only strengthens the bound. -/
abbrev Centre (K : Type*) [Field K] := InfinitePlace K → ℂ

def Inside (x : K) (θ : Centre K) (r : ℝ) : Prop :=
  ∀ v : InfinitePlace K, ‖v.embedding x - θ v‖ ≤ r

def Hits (α : Freq K) (θ : Centre K) (r : ℝ) : Prop :=
  ∃ x : K, project x = α ∧ Inside x θ r

theorem lift_bound (jr : NumberFieldJointRadical K) {L ε : ℝ} (hl : 0 < L) (he : 0 < ε) :
    ∃ M : ℕ, ∀ {B A T : ℝ}, 1 ≤ B → 1 ≤ T → A * B ^ ε ≤ T ^ deg K →
      ∀ (s : Finset (Freq K)) (f : Freq K → K),
        (∀ α ∈ s, Budget B A (conductor α)) →
        (∀ α ∈ s, project (f α) = α) →
        (∀ α ∈ s, ∀ v : InfinitePlace K, v (f α) ≤ L) →
        (∀ α ∈ s, ∀ β ∈ s, ∀ v : InfinitePlace K, v (f α - f β) * T ≤ L) →
        s.card ≤ M := by
  obtain ⟨η,hη,hclear⟩ := exists_scale K
  obtain ⟨M,hM⟩ := patch_bound jr (L := (η : ℝ) * L) (by positivity) he
  refine ⟨M, ?_⟩
  intro B A T hb ht ha s f hbudget hproj hsize hclose
  let g := fun α => (η : K) * f α
  have hinj : Set.InjOn g (s : Set (Freq K)) := by
    intro α hα β hβ e
    have h : f α = f β := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hη.ne') e
    exact (hproj α hα).symm.trans ((congrArg project h).trans (hproj β hβ))
  rw [← Finset.card_image_of_injOn hinj]
  apply hM hb ht ha
  constructor
  · intro x hx
    obtain ⟨α,hα,rfl⟩ := Finset.mem_image.mp hx
    apply scaled_budget hclear
    rw [hproj _ hα]
    exact hbudget _ hα
  · intro x hx v
    obtain ⟨α,hα,rfl⟩ := Finset.mem_image.mp hx
    unfold g
    rw [place_mul, place_nat]
    exact mul_le_mul_of_nonneg_left (hsize _ hα v) (Nat.cast_nonneg _)
  · intro x hx y hy v
    obtain ⟨α,hα,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨β,hβ,rfl⟩ := Finset.mem_image.mp hy
    unfold g
    rw [← mul_sub, place_mul, place_nat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hclose _ hα _ hβ v) (Nat.cast_nonneg _)

theorem ball_bound (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, ∀ {B A T : ℝ}, 1 ≤ B → 1 ≤ T → A * B ^ ε ≤ T ^ deg K →
      ∀ (θ : Centre K) (s : Finset (Freq K)),
        (∀ α ∈ s, Budget B A (conductor α)) →
        (∀ α ∈ s, Hits α θ (1 / T)) → s.card ≤ M := by
  have hp : 0 < frame K := zero_lt_one.trans_le (frame_ge_one K)
  obtain ⟨M,hM⟩ := lift_bound jr (L := 2 + frame K) (by positivity) he
  refine ⟨M, ?_⟩
  intro B A T hb ht ha θ s hbudget hhit
  obtain hempty | ⟨γ,hγ⟩ := s.eq_empty_or_nonempty
  · simp [hempty]
  have ht' : 0 < T := zero_lt_one.trans_le ht
  choose! f hf hi using hhit
  have hd (α) (hα : α ∈ s) (β) (hβ : β ∈ s) (v : InfinitePlace K) :
      v (f α - f β) * T ≤ 2 := by
    apply (mul_le_mul_of_nonneg_right (place_near (hi _ hα v) (hi _ hβ v)) ht'.le).trans
    rw [mul_assoc, div_mul_cancel₀ _ ht'.ne', mul_one]
  apply hM hb ht ha s (fun α => f α - f γ + reduced γ) hbudget
  · intro α hα
    rw [map_add, map_sub, hf _ hα, hf _ hγ, project_reduced, sub_add_cancel]
  · intro α hα v
    apply (place_add_le _ _ _).trans
    exact add_le_add ((le_mul_of_one_le_right (place_nonneg _ _) ht).trans
      (hd _ hα _ hγ v)) (arch_reduced γ v)
  · intro α hα β hβ v
    rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
    exact (hd _ hα _ hβ v).trans (le_add_of_nonneg_right hp.le)

/-- The conductor restrictions, with the unit ideal allowed. -/
def Allowed (B R : ℝ) (α : Freq K) : Prop :=
  mass (conductor α) ≤ B ∧ supportMass (conductor α) ≤ R

theorem scale_eq {B R ε : ℝ} (hb : 0 < B) :
    B * R * B ^ ε = B ^ (1 + ε) * R := by
  rw [Real.rpow_add hb, Real.rpow_one]
  ring

theorem scale_ge_one {B R ε : ℝ} (hb : 1 ≤ B) (hr : 1 ≤ R) (he : 0 < ε) :
    1 ≤ B ^ (1 + ε) * R :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hb (by positivity)) hr

/-- Theorem 1(i), uniformly over finite sets of hits. -/
theorem local_count (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, ∀ {B R : ℝ}, 2 ≤ B → 1 ≤ R →
      ∀ (θ : Centre K) (s : Finset (Freq K)),
        (∀ α ∈ s, Allowed B R α) →
        (∀ α ∈ s, Hits α θ (1 / radius K (B ^ (1 + ε) * R))) → s.card ≤ M := by
  obtain ⟨M,hM⟩ := ball_bound jr he
  refine ⟨M, ?_⟩
  intro B R hb hr θ s ha hh
  have hb' : 1 ≤ B := by linarith
  have hs := scale_ge_one hb' hr he
  refine hM hb' (radius_one_le K hs) (A := B * R) ?_ θ s
    (fun α hα => Budget.rectangle (ha α hα).1 (ha α hα).2) hh
  rw [radius_pow K (zero_le_one.trans hs), scale_eq (zero_lt_one.trans_le hb')]

end IdealSieve
