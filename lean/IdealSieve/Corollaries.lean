import IdealSieve.Powers

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## The two estimates for powers and full ideals -/

theorem power_exponent {h : ℕ} (hh : 0 < h) {Q : ℝ} (hq : 0 < Q) (ε : ℝ) :
    (Q ^ h) ^ (1 + ε / h) * Q = Q ^ ((h : ℝ) + 1 + ε) := by
  have hp : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  rw [← Real.rpow_natCast_mul hq.le, show (h : ℝ) + 1 + ε = h * (1 + ε / h) + 1 by
    field_simp; ring, Real.rpow_add hq _ (1 : ℝ), Real.rpow_one]

theorem full_exponent {B : ℝ} (hb : 0 < B) (h : ℕ) (ε : ℝ) :
    B ^ (1 + ε) * B ^ (h : ℝ)⁻¹ = B ^ (1 + 1 / (h : ℝ) + ε) := by
  rw [← Real.rpow_add hb]
  congr 1
  ring

theorem power_subset_estimate (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε)
    {h : ℕ} (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q N : ℝ}, 1 ≤ Q → 1 ≤ N →
      ∀ (w : Centre K) (s : Finset (𝓞 K)), s ⊆ box w N →
      ∀ c : 𝓞 K → ℂ, (∑ α ∈ powers K h Q, ‖transform s c α‖ ^ 2) ≤
        C * (N + Q ^ ((h : ℝ) + 1 + ε)) * energy s c := by
  obtain ⟨C,hc,hC⟩ := subfamily_sieve jr (ε := ε / h) (by positivity)
  refine ⟨C,hc,?_⟩
  intro Q N hq hn w s hs c
  rw [← power_exponent hh (zero_lt_one.trans_le hq)]
  exact hC (one_le_pow₀ hq) hq hn w s hs _ (fun _ hα => power_allowed hh hα) c

/-- Corollary 2(a) in the iterated ideal and primitive frequency convention. -/
theorem power_sieve (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε)
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q N : ℝ}, 2 ≤ Q → 1 ≤ N →
      ∀ (w : Centre K) (c : 𝓞 K → ℂ),
        (∑ I ∈ ideals K Q, ∑ α ∈ primitive (I ^ h), ‖transform (box w N) c α‖ ^ 2) ≤
          C * (N + Q ^ ((h : ℝ) + 1 + ε)) * energy (box w N) c := by
  have hh' : 0 < h := by omega
  obtain ⟨C,hc,hC⟩ := power_subset_estimate jr he hh'
  refine ⟨C,hc,?_⟩
  intro Q N hq hn w c
  have h := hC (Q := Q) (by linarith) hn w _ (Finset.Subset.refl _) c
  rwa [power_sum hh'] at h

theorem full_subset_estimate (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε)
    {h : ℕ} (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B N : ℝ}, 1 ≤ B → 1 ≤ N →
      ∀ (w : Centre K) (s : Finset (𝓞 K)), s ⊆ box w N →
      ∀ c : 𝓞 K → ℂ, (∑ α ∈ fullFamily K h B, ‖transform s c α‖ ^ 2) ≤
        C * (N + B ^ (1 + 1 / (h : ℝ) + ε)) * energy s c := by
  obtain ⟨C,hc,hC⟩ := subfamily_sieve jr he
  refine ⟨C,hc,?_⟩
  intro B N hb hn w s hs c
  rw [← full_exponent (zero_lt_one.trans_le hb)]
  exact hC hb (Real.one_le_rpow hb (by positivity)) hn w s hs _
    (fun _ hα => full_allowed hh hα) c

/-- Corollary 2(b). -/
theorem full_sieve (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε)
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B N : ℝ}, 2 ≤ B → 1 ≤ N →
      ∀ (w : Centre K) (c : 𝓞 K → ℂ),
        (∑ α ∈ fullFamily K h B, ‖transform (box w N) c α‖ ^ 2) ≤
          C * (N + B ^ (1 + 1 / (h : ℝ) + ε)) * energy (box w N) c := by
  obtain ⟨C,hc,hC⟩ := full_subset_estimate jr he (h := h) (by omega)
  exact ⟨C,hc,fun {_ _} hb hn w c => hC (by linarith) hn w _ (Finset.Subset.refl _) c⟩

end IdealSieve
