import IdealSieve.UnitAction
import IdealSieve.Corollaries

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Corollary 4 -/

theorem rectangle_estimate (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B R : ℝ}, 1 ≤ B → 1 ≤ R →
      ∀ r : InfinitePlace K → ℝ, (∀ v, 0 < r v) → 1 ≤ content r →
      ∀ (w : Centre K) (t : Finset (Freq K)), (∀ α ∈ t, Allowed B R α) →
      ∀ c : 𝓞 K → ℂ, (∑ α ∈ t, ‖transform (rect w r) c α‖ ^ 2) ≤
        C * (content r + B ^ (1 + ε) * R) * energy (rect w r) c := by
  obtain ⟨C,hc,h⟩ := subfamily_sieve jr he
  obtain ⟨D,hd,hd'⟩ := balance K
  have hp := one_le_pow₀ (n := deg K) hd
  refine ⟨C * D ^ deg K, mul_pos hc (zero_lt_one.trans_le hp), ?_⟩
  intro B R hb hr r hpos hn w t ht c
  obtain ⟨u,hu⟩ := hd' r hpos hn
  have hf : ∀ α ∈ t.image (u⁻¹ • ·), Allowed B R α := by
    intro α ha
    obtain ⟨β,hβ,rfl⟩ := Finset.mem_image.mp ha
    simpa only [Allowed, conductor_unit] using ht β hβ
  have ha := h hb hr (one_le_mul_of_one_le_of_one_le hp hn) _ _
    (rect_into_box hn hd hu w) _ hf (fun n => c (u⁻¹ • n))
  rw [Finset.sum_image (MulAction.injective u⁻¹).injOn, energy_unit] at ha
  simp only [transform_unit] at ha
  apply ha.trans
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _ _)
  rw [mul_assoc C, mul_add (D ^ deg K)]
  have h₁ := zero_le_one.trans hb
  have h₂ := zero_le_one.trans hr
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (le_mul_of_one_le_left (show 0 ≤ B ^ (1 + ε) * R by positivity) hp) _) hc.le

theorem rectangle_radical (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B R : ℝ}, 2 ≤ B → 1 ≤ R →
      ∀ r : InfinitePlace K → ℝ, (∀ v, 0 < r v) → 1 ≤ content r →
      ∀ (w : Centre K) (c : 𝓞 K → ℂ),
        (∑ α ∈ family K B R, ‖transform (rect w r) c α‖ ^ 2) ≤
          C * (content r + B ^ (1 + ε) * R) * energy (rect w r) c := by
  obtain ⟨C,hc,h⟩ := rectangle_estimate jr he
  refine ⟨C,hc,?_⟩
  intro B R hb hr r hp hn w c
  exact h (by linarith) hr r hp hn w _ (fun _ ha => mem_family.mp ha) c

theorem rectangle_power (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε)
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : ℝ}, 2 ≤ Q →
      ∀ r : InfinitePlace K → ℝ, (∀ v, 0 < r v) → 1 ≤ content r →
      ∀ (w : Centre K) (c : 𝓞 K → ℂ),
        (∑ I ∈ ideals K Q, ∑ α ∈ primitive (I ^ h), ‖transform (rect w r) c α‖ ^ 2) ≤
          C * (content r + Q ^ ((h : ℝ) + 1 + ε)) * energy (rect w r) c := by
  have h₀ : 0 < h := by omega
  obtain ⟨C,hc,hC⟩ := rectangle_estimate jr (ε := ε / h) (by positivity)
  refine ⟨C,hc,?_⟩
  intro Q hQ r hp hn w c
  have hq : 1 ≤ Q := by linarith
  have ht := hC (one_le_pow₀ (n := h) hq) hq r hp hn w (powers K h Q)
    (fun _ ha => power_allowed h₀ ha) c
  rwa [power_sum h₀, power_exponent h₀ (zero_lt_one.trans_le hq)] at ht

theorem rectangle_full (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε)
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ}, 2 ≤ B →
      ∀ r : InfinitePlace K → ℝ, (∀ v, 0 < r v) → 1 ≤ content r →
      ∀ (w : Centre K) (c : 𝓞 K → ℂ),
        (∑ α ∈ fullFamily K h B, ‖transform (rect w r) c α‖ ^ 2) ≤
          C * (content r + B ^ (1 + 1 / (h : ℝ) + ε)) * energy (rect w r) c := by
  obtain ⟨C,hc,hC⟩ := rectangle_estimate jr he
  refine ⟨C,hc,?_⟩
  intro B hB r hp hn w c
  have hb : 1 ≤ B := by linarith
  rw [← full_exponent (zero_lt_one.trans_le hb)]
  exact hC hb (Real.one_le_rpow hb (by positivity)) r hp hn w _
    (fun _ hα => full_allowed (by omega) hα) c

end IdealSieve
