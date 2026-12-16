import IdealSieve.TestVectors
import IdealSieve.Elements

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Unconditional lower bounds on the centred boxes -/

open UniqueFactorizationMonoid

theorem power_lower (K : Type*) [Field K] [NumberField K] {h : ℕ} (hh : 0 < h) :
    ∃ a : ℝ, 0 < a ∧ ∀ {Q N : ℝ}, 1 ≤ Q → 1 ≤ N →
      ∃ c : 𝓞 K → ℂ, 0 < energy (disc K N) c ∧
        a * (N + Q ^ (h + 1)) * energy (disc K N) c ≤
          ∑ I ∈ ideals K Q, ∑ α ∈ primitive (I ^ h), ‖transform (disc K N) c α‖ ^ 2 := by
  obtain ⟨a,ha,hA⟩ := principal_lower_test K hh
  refine ⟨a,ha,?_⟩
  intro Q N hq hn
  obtain ⟨c,hc,htest⟩ := hA hq hn
  exact ⟨c,hc,htest.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hi => (mem_principalRoots.mp hi).1) (fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

theorem powers_in_full (K : Type*) [Field K] [NumberField K] {h : ℕ} (hh : 0 < h)
    {B : ℝ} (hb : 1 ≤ B) :
    powers K h (B ^ (h : ℝ)⁻¹) ⊆ fullFamily K h B := by
  intro α ha
  obtain ⟨I,⟨hi,hm⟩,he⟩ := mem_powers.mp ha
  rw [mem_fullFamily, he, mass_pow, full_iff (pow_ne_zero _ hi), radical_pow I hh.ne']
  have hv := pow_le_pow_left₀ (mass_nonneg _) hm h
  rw [Real.rpow_inv_natCast_pow (zero_le_one.trans hb) hh.ne'] at hv
  exact ⟨hv,pow_dvd_pow_of_dvd radical_dvd_self h⟩

theorem full_lower (K : Type*) [Field K] [NumberField K] {h : ℕ} (hh : 0 < h) :
    ∃ a : ℝ, 0 < a ∧ ∀ {B N : ℝ}, 1 ≤ B → 1 ≤ N →
      ∃ c : 𝓞 K → ℂ, 0 < energy (disc K N) c ∧
        a * (N + B ^ (1 + 1 / (h : ℝ))) * energy (disc K N) c ≤
          ∑ α ∈ fullFamily K h B, ‖transform (disc K N) c α‖ ^ 2 := by
  obtain ⟨a,ha,hA⟩ := power_lower K hh
  refine ⟨a,ha,?_⟩
  intro B N hb hn
  obtain ⟨c,hc,htest⟩ := hA (Real.one_le_rpow hb (show 0 ≤ (h : ℝ)⁻¹ by positivity)) hn
  refine ⟨c,hc,?_⟩
  rw [pow_succ, Real.rpow_inv_natCast_pow (zero_le_one.trans hb) hh.ne', ← power_sum hh] at htest
  rw [Real.rpow_add (zero_lt_one.trans_le hb), Real.rpow_one, one_div]
  exact htest.trans (Finset.sum_le_sum_of_subset_of_nonneg (powers_in_full K hh hb)
    (fun _ _ _ => sq_nonneg _))

theorem element_lower (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K] {h : ℕ} (hh : 0 < h) :
    ∃ a : ℝ, 0 < a ∧ ∀ {δ : K}, δ ^ 2 = (discr K : K) →
      ∀ {Q N : ℝ}, 1 ≤ Q → 1 ≤ N → ∃ c : 𝓞 K → ℂ, 0 < energy (disc K N) c ∧
        a * (N + Q ^ (h + 1)) * energy (disc K N) c ≤ elementSum δ h Q N c := by
  obtain ⟨a,ha,hA⟩ := principal_lower_test K hh
  letI := imaginary_units_finite K
  have hu : (1 : ℝ) ≤ Nat.card (𝓞 K)ˣ := by
    exact_mod_cast (show 1 ≤ Nat.card (𝓞 K)ˣ from Nat.card_pos)
  refine ⟨a,ha,?_⟩
  intro δ hδ Q N hq hn
  obtain ⟨c,hc,htest⟩ := hA hq hn
  refine ⟨c,hc,?_⟩
  rw [element_identity hδ h (zero_le_one.trans hq)]
  exact htest.trans (le_mul_of_one_le_left (principalSum_nonneg _ _ _ _) hu)

end IdealSieve
