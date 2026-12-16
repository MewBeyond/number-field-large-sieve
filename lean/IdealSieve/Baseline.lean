import IdealSieve.Sieve

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Unconditional spacing and the unrestricted large sieve -/

theorem one_le_mass {I : Ideal (𝓞 K)} (hi : I ≠ 0) : 1 ≤ mass I := by
  have h := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi)
  unfold mass
  exact_mod_cast (show 1 ≤ I.absNorm from h)

theorem separation {x y : K} (h : x ≠ y) {B : ℝ} (hx : mass (den x) ≤ B)
    (hy : mass (den y) ≤ B) : 1 ≤ vol (x - y) * B ^ 2 := by
  apply (one_le_mass (den_ne_zero (ratio x y))).trans
  apply (ratio_den_mass h).trans
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hx hy (mass_nonneg _)
    ((mass_nonneg _).trans hx)) (vol_pos (sub_ne_zero.mpr h)).le

theorem cell_spacing {η : ℕ} (hn : 0 < η)
    (hc : ∀ u ∈ codifferent K, (η : K) * u ∈ (1 : Fr K))
    {B : ℝ} {α β : Freq K} (hd : α ≠ β) (ha : mass (conductor α) ≤ B)
    (hb : mass (conductor β) ≤ B) {L : ℕ} (hl : 0 < L) (he : cell hl α = cell hl β) :
    (L : ℝ) ^ deg K ≤ (η * frame K) ^ deg K * B ^ 2 := by
  let x := (η : K) * reduced α
  let y := (η : K) * reduced β
  have hxy : x ≠ y := by
    intro h
    have h' : reduced α = reduced β := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h
    exact hd ((project_reduced α).symm.trans ((congrArg project h').trans (project_reduced β)))
  have hη (a : Freq K) (h : mass (conductor a) ≤ B) :
      mass (den ((η : K) * reduced a)) ≤ B := by
    have h₁ := Budget.rectangle h (le_refl (supportMass (conductor a)))
    rw [← project_reduced a] at h₁
    exact (scaled_budget hc h₁).1
  have hsep := separation hxy (hη α ha) (hη β hb)
  have hp : (0 : ℝ) < L := Nat.cast_pos.mpr hl
  have hd' : vol (x - y) * (L : ℝ) ^ deg K ≤ (η * frame K) ^ deg K := by
    apply vol_scaled_le hp.le
    intro v
    unfold x y
    rw [← mul_sub, place_mul, place_nat, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hv := arch_point_difference (by positivity) (cell_close hl he) v
    apply (mul_le_mul_of_nonneg_right hv hp.le).trans
    rw [mul_assoc, div_mul_cancel₀ _ hp.ne', mul_one]
  calc
    _ ≤ vol (x - y) * B ^ 2 * (L : ℝ) ^ deg K :=
      le_mul_of_one_le_left (by positivity) hsep
    _ = vol (x - y) * (L : ℝ) ^ deg K * B ^ 2 := mul_right_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hd' (sq_nonneg _)

theorem unrestricted_sieve (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ {B N : ℝ}, 1 ≤ B → 1 ≤ N →
      ∀ (w : Centre K) (s : Finset (𝓞 K)), s ⊆ box w N →
      ∀ (t : Finset (Freq K)), (∀ α ∈ t, mass (conductor α) ≤ B) →
      ∀ c : 𝓞 K → ℂ, (∑ α ∈ t, ‖transform s c α‖ ^ 2) ≤
        C * (N + B ^ 2) * energy s c := by
  obtain ⟨η,hn,hc⟩ := exists_scale K
  let D := (η * frame K) ^ deg K + 1
  have hf := zero_lt_one.trans_le (frame_ge_one K)
  have hD : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  have hp := sieveFactor_pos K 1
  refine ⟨sieveFactor K 1 * D, mul_pos hp (zero_lt_one.trans_le hD), ?_⟩
  intro B N hb hN w s hs t ht c
  have hx := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (n := 2) hb)
  have hL {L : ℕ} (hl : 0 < L) (hmesh : radius K (D * B ^ 2) ≤ L) (b : Grid (Index K) L) :
      (t.filter fun α => cell hl α = b).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro α hα β hβ
    obtain ⟨hα,h₁⟩ := Finset.mem_filter.mp hα
    obtain ⟨hβ,h₂⟩ := Finset.mem_filter.mp hβ
    by_contra h
    have hu := cell_spacing hn hc h (ht _ hα) (ht _ hβ) hl (h₁.trans h₂.symm)
    have he := pow_le_pow_left₀ (zero_le_one.trans (radius_one_le K hx)) hmesh (deg K)
    rw [radius_pow K (zero_le_one.trans hx)] at he
    have h' := he.trans hu
    unfold D at h'
    nlinarith
  apply (sieve_of_density hx hN t hL w s hs c).trans
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _ _)
  rw [mul_assoc (sieveFactor K 1), mul_add D]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (le_mul_of_one_le_left (zero_le_one.trans hN) hD) _) hp.le

end IdealSieve
