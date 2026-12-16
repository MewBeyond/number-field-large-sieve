import IdealSieve.IdealCount
import IdealSieve.Totient

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## A first moment bound for the reciprocal prime divisors -/

open UniqueFactorizationMonoid

theorem telescoping_sq {C n : ℝ} (hn : 1 ≤ n) :
    (2 * C ^ 2 - 2 * C ^ 2 / n) + (C / n) ^ 2 ≤ 2 * C ^ 2 - 2 * C ^ 2 / (n + 1) := by
  have hp := zero_lt_one.trans_le hn
  field_simp
  nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hn)]

theorem reciprocal_sq {C : ℝ}
    (hu : ∀ X : ℝ, 1 ≤ X → ((ideals K X).card : ℝ) ≤ C * X)
    (s : Finset (Ideal (𝓞 K))) (hs : ∀ I ∈ s, I ≠ 0) :
    (∑ I ∈ s, (1 / mass I) ^ 2) ≤ 2 * C ^ 2 - 2 * C ^ 2 / (s.card + (1 : ℝ)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨I,hi,hmax⟩ := Finset.exists_max_image s mass hne
    have hI := hs I hi
    have hm := mass_pos hI
    have hle : (s.card : ℝ) ≤ C * mass I := by
      have ht : s ⊆ ideals K (mass I) := fun J hj => mem_ideals.mpr ⟨hs J hj,hmax J hj⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card ht)).trans (hu _ (one_le_mass hI))
    have hn : 1 ≤ (s.card : ℝ) := by
      exact_mod_cast (show 1 ≤ s.card from Finset.card_pos.mpr hne)
    have he : ((s.erase I).card : ℝ) + 1 = s.card := by
      exact_mod_cast Finset.card_erase_add_one hi
    have h₁ := ih (s.erase I) (Finset.erase_ssubset hi)
      (fun J hj => hs J (Finset.mem_of_mem_erase hj))
    rw [he] at h₁
    have h₂ : 1 / mass I ≤ C / s.card := by
      rw [div_le_div_iff₀ hm (zero_lt_one.trans_le hn), one_mul]
      exact hle
    rw [← Finset.sum_erase_add _ _ hi]
    exact (add_le_add h₁ (pow_le_pow_left₀ (by positivity) h₂ 2)).trans (telescoping_sq hn)

theorem multiples_bound {C : ℝ}
    (hu : ∀ X : ℝ, 1 ≤ X → ((ideals K X).card : ℝ) ≤ C * X)
    {X : ℝ} {p : Ideal (𝓞 K)} (hp : p ∈ ideals K X) :
    (((ideals K X).filter (p ∣ ·)).card : ℝ) ≤ C * (X / mass p) := by
  obtain ⟨hp',hx⟩ := mem_ideals.mp hp
  have hm := mass_pos hp'
  have ht : (ideals K X).filter (p ∣ ·) ⊆ (ideals K (X / mass p)).image (p * ·) := by
    intro I hi
    obtain ⟨hi,J,rfl⟩ := Finset.mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := mem_ideals.mp hi
    rw [mass_mul, mul_comm] at h₂
    exact Finset.mem_image.mpr ⟨J,mem_ideals.mpr ⟨right_ne_zero_of_mul h₁,
      (le_div_iff₀ hm).mpr h₂⟩,rfl⟩
  exact (Nat.cast_le.mpr ((Finset.card_le_card ht).trans Finset.card_image_le)).trans
    (hu _ ((one_le_div hm).mpr hx))

def loadSum (I : Ideal (𝓞 K)) := ∑ p ∈ primeFactors I, 1 / mass p

theorem loadSum_nonneg (I : Ideal (𝓞 K)) : 0 ≤ loadSum I :=
  Finset.sum_nonneg fun p _ => one_div_nonneg.mpr (mass_nonneg p)

theorem loadSum_mean (K : Type*) [Field K] [NumberField K] :
    ∃ A : ℝ, 0 < A ∧ ∀ X : ℝ, 1 ≤ X → (∑ I ∈ ideals K X, loadSum I) ≤ A * X := by
  obtain ⟨C,hc,hu⟩ := ideals_upper K
  refine ⟨C * (2 * C ^ 2), by positivity, fun X hx => ?_⟩
  have hx' := zero_lt_one.trans_le hx
  let s := ideals K X
  have hs (I) (hi : I ∈ s) := (mem_ideals.mp hi).1
  have hsum := (reciprocal_sq hu s hs).trans (sub_le_self _ (by positivity))
  calc
    _ ≤ ∑ I ∈ s, ∑ p ∈ s, if p ∣ I then 1 / mass p else 0 := by
      apply Finset.sum_le_sum
      intro I hi
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ =>
        one_div_nonneg.mpr (mass_nonneg p))
      intro p hp
      obtain ⟨h₁,h₂⟩ := (prime_factor (hs I hi)).mp hp
      exact Finset.mem_filter.mpr ⟨mem_ideals.mpr ⟨h₁.ne_zero,
        (mass_mono h₂ (hs I hi)).trans (mem_ideals.mp hi).2⟩,h₂⟩
    _ = ∑ p ∈ s, ∑ I ∈ s, if p ∣ I then 1 / mass p else 0 := Finset.sum_comm
    _ ≤ ∑ p ∈ s, C * X * (1 / mass p) ^ 2 := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (multiples_bound hu hp)
        (one_div_nonneg.mpr (mass_nonneg p))).trans
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_right_comm C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hc.le) hx'.le

end IdealSieve
