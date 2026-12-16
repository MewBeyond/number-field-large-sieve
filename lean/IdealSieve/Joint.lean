import IdealSieve.Pair

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## A shared factor in a joint radical -/

open UniqueFactorizationMonoid

/-- The norm of the radical of an ideal. -/
def supportMass (I : Ideal (𝓞 K)) : ℝ := mass (radical I)

theorem supportMass_pos (I : Ideal (𝓞 K)) : 0 < supportMass I :=
  mass_pos radical_ne_zero

theorem supportMass_mono {I J : Ideal (𝓞 K)} (h : I ∣ J) (hJ : J ≠ 0) :
    supportMass I ≤ supportMass J :=
  mass_mono (radical_dvd_radical h hJ) radical_ne_zero

theorem supportMass_le {I : Ideal (𝓞 K)} (hI : I ≠ 0) : supportMass I ≤ mass I :=
  mass_mono radical_dvd_self hI

/-- The support of this ideal records the three marked reductions. -/
def contact (z : K) := num z * den z * num (1 - z)

/-- Each prime ideal is counted at most once across all coordinates. -/
def joint {m : ℕ} (z : Fin m → K) := radical (∏ i, contact (z i))

theorem shared_factor_dvd {m : ℕ} (hm : m ≠ 0) (a : Ideal (𝓞 K))
    (b c : Fin m → Ideal (𝓞 K)) :
    radical (∏ i, a * (b i * c i)) ∣ a * ∏ i, b i * radical (c i) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply radical_mul_dvd.trans
  rw [radical_pow _ hm]
  apply mul_dvd_mul radical_dvd_self
  apply radical_prod_dvd.trans
  exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ =>
    radical_mul_dvd.trans (mul_dvd_mul radical_dvd_self dvd_rfl)

theorem contact_ratio_dvd {x y : K} (h : x ≠ y) :
    contact (ratio x y) ∣ (num y * den y) * (den (ratio x y) * num x * den x) := by
  have he := mul_dvd_mul (mul_dvd_mul (ratio_num_dvd h) (dvd_refl (den (ratio x y))))
    (one_sub_ratio_num_dvd h)
  convert he using 1
  ac_rfl

theorem joint_dvd {m : ℕ} (hm : m ≠ 0) {y : K} (hy : y ≠ 0)
    {x : Fin m → K} (hx : ∀ i, x i ≠ 0) (h : ∀ i, x i ≠ y) :
    joint (fun i => ratio (x i) y) ∣
      (num y * den y) * ∏ i, den (ratio (x i) y) * num (x i) * radical (den (x i)) := by
  apply dvd_trans _ (shared_factor_dvd hm (num y * den y)
    (fun i => den (ratio (x i) y) * num (x i)) (fun i => den (x i)))
  apply radical_dvd_radical
  · exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => contact_ratio_dvd (h i)
  · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      mul_ne_zero (mul_ne_zero (num_ne_zero hy) (den_ne_zero y))
        (mul_ne_zero (mul_ne_zero (den_ne_zero _) (num_ne_zero (hx i))) (den_ne_zero _))

theorem joint_mass {m : ℕ} (hm : m ≠ 0) {y : K} (hy : y ≠ 0)
    {x : Fin m → K} (hx : ∀ i, x i ≠ 0) (h : ∀ i, x i ≠ y) :
    mass (joint fun i => ratio (x i) y) ≤ mass (num y) * mass (den y) *
      ∏ i, mass (den (ratio (x i) y)) * mass (num (x i)) * supportMass (den (x i)) := by
  have hd := joint_dvd hm hy hx h
  have hz := mass_mono hd (mul_ne_zero (mul_ne_zero (num_ne_zero hy) (den_ne_zero y))
    (Finset.prod_ne_zero_iff.mpr fun i _ =>
      mul_ne_zero (mul_ne_zero (den_ne_zero _) (num_ne_zero (hx i))) radical_ne_zero))
  simpa only [mass_mul, mass_prod, supportMass] using hz

end IdealSieve
