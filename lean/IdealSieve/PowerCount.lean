import IdealSieve.PrincipalDensity

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Sharp order of the number of power conductors counted with their characters -/

open UniqueFactorizationMonoid

theorem exp_loss {x : ℝ} (hx : 2 ≤ x) : Real.exp (-2 * (1 / x)) ≤ 1 - 1 / x := by
  have hp : 0 < x := by linarith
  have ht : 1 / x ≤ 1 / (2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hx
  have hv : 0 < 1 - 1 / x := by linarith
  rw [← Real.le_log_iff_exp_le hv]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [Real.log_inv] at h
  have hu : (1 - 1 / x)⁻¹ ≤ 1 + 2 * (1 / x) := by
    rw [inv_le_iff_one_le_mul₀ hv]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (one_div_pos.mpr hp).le]
  linarith

theorem primitive_power_lower {I : Ideal (𝓞 K)} (hi : I ≠ 0) {T : ℝ} (ht : loadSum I ≤ T)
    {h : ℕ} (hh : 0 < h) :
    mass I ^ h * Real.exp (-2 * T) ≤ ((primitive (I ^ h)).card : ℝ) := by
  rw [primitive_card (pow_ne_zero h hi), mass_pow, primeFactors_pow _ hh.ne']
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (mass_nonneg _) _)
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (show (-2 : ℝ) ≤ 0 by norm_num))
  apply he.trans
  rw [loadSum, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le)
    (fun p hp => exp_loss (prime_mass ((prime_factor hi).mp hp).1))

theorem principal_power_count (K : Type*) [Field K] [NumberField K] {h : ℕ} (hh : 0 < h) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 1 ≤ X →
      c * X ^ (h + 1) ≤ ∑ I ∈ principalRoots K X, ((primitive (I ^ h)).card : ℝ) := by
  obtain ⟨a,b,T,ha,hb,_,hd⟩ := many_principal K
  refine ⟨b * a ^ h * Real.exp (-2 * T), by positivity, fun X hx => ?_⟩
  obtain ⟨s,hs,hs',hm⟩ := hd X hx
  have hx' := zero_lt_one.trans_le hx
  calc
    _ = b * X * ((a * X) ^ h * Real.exp (-2 * T)) := by rw [pow_succ, mul_pow]; ring
    _ ≤ (s.card : ℝ) * ((a * X) ^ h * Real.exp (-2 * T)) :=
      mul_le_mul_of_nonneg_right hs' (by positivity)
    _ = ∑ _I ∈ s, (a * X) ^ h * Real.exp (-2 * T) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ I ∈ s, ((primitive (I ^ h)).card : ℝ) := by
      apply Finset.sum_le_sum
      intro I hi
      obtain ⟨hi',ht⟩ := hm I hi
      have hI := (mem_ideals.mp (mem_principalRoots.mp (hs hi)).1).1
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi' h)
        (Real.exp_pos _).le).trans (primitive_power_lower hI ht hh)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)

theorem power_count_lower (K : Type*) [Field K] [NumberField K] {h : ℕ} (hh : 0 < h) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 1 ≤ X → c * X ^ (h + 1) ≤ (powers K h X).card := by
  obtain ⟨c,hc,hC⟩ := principal_power_count K hh
  refine ⟨c,hc,fun X hx => ?_⟩
  have he := power_sum (K := K) hh X (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at he
  rw [he]
  exact (hC X hx).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hi => (mem_principalRoots.mp hi).1) (fun _ _ _ => Nat.cast_nonneg _))

theorem power_count_upper (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 0 < h → ∀ X : ℝ, 1 ≤ X →
      ((powers K h X).card : ℝ) ≤ C * X ^ (h + 1) := by
  obtain ⟨C,hc,hu⟩ := ideals_upper K
  refine ⟨C,hc,fun h hh X hx => ?_⟩
  have he := power_sum (K := K) hh X (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at he
  rw [he]
  have ht : ∀ I ∈ ideals K X, ((primitive (I ^ h)).card : ℝ) ≤ X ^ h := by
    intro I hi
    obtain ⟨hI,hx'⟩ := mem_ideals.mp hi
    have hm := pow_le_pow_left₀ (mass_nonneg _) hx' h
    rw [← mass_pow] at hm
    exact (Nat.cast_le.mpr (primitive_le (pow_ne_zero _ hI))).trans hm
  have hs := Finset.sum_le_card_nsmul _ _ _ ht
  rw [nsmul_eq_mul] at hs
  apply hs.trans
  rw [pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu _ hx) (pow_nonneg (zero_le_one.trans hx) _)

end IdealSieve
