import IdealSieve.Denominator
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K]

/-! ## The two-point map and its ideal inclusions -/

def ratio (x y : K) : K := x / (x - y)

theorem ratio_ne_zero {x y : K} (hx : x ≠ 0) (h : x ≠ y) : ratio x y ≠ 0 :=
  div_ne_zero hx (sub_ne_zero.mpr h)

theorem one_sub_ratio (x y : K) (h : x ≠ y) : 1 - ratio x y = ratio y x := by
  unfold ratio
  have h' := sub_ne_zero.mpr h
  rw [show y - x = -(x - y) by ring, div_neg]
  field_simp
  ring
theorem ratio_ne_one {x y : K} (hy : y ≠ 0) (h : x ≠ y) : ratio x y ≠ 1 :=
  Ne.symm (sub_ne_zero.mp ((one_sub_ratio x y h).symm ▸ ratio_ne_zero hy h.symm))

theorem ratio_inj {x u y : K} (hy : y ≠ 0) (h : x ≠ y) (h' : u ≠ y)
    (he : ratio x y = ratio u y) : x = u := by
  have he' := (div_eq_div_iff (sub_ne_zero.mpr h) (sub_ne_zero.mpr h')).mp he
  apply mul_right_cancel₀ hy
  linear_combination -he'

variable [NumberField K]

theorem mul_den_mem_one {x : K} {b : K} (h : b ∈ (den x : Fr K)) :
    x * b ∈ (1 : Fr K) := line_mul_le.mp (line_den_le_one x) _ h

theorem line_difference (x y : K) :
    line (x - y) * (↑(den x * den y) : Fr K) ≤ 1 := by
  apply line_mul_le.mpr
  intro b hb
  have hx := mul_den_mem_one (x := x)
    ((FractionalIdeal.coeIdeal_le_coeIdeal K).mpr Ideal.mul_le_right hb)
  have hy := mul_den_mem_one (x := y)
    ((FractionalIdeal.coeIdeal_le_coeIdeal K).mpr Ideal.mul_le_left hb)
  rw [sub_mul]
  exact ((1 : Fr K) : Submodule (𝓞 K) K).sub_mem hx hy

theorem ratio_mul_difference {x y : K} (h : x ≠ y) :
    line (ratio x y) * line (x - y) = line x := by
  rw [line_mul, ratio, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

theorem ratio_den {x y : K} (h : x ≠ y) :
    line (x - y) * (↑(den x * den y) : Fr K) ≤ (den (ratio x y) : Fr K) := by
  apply (le_multipliers (line_difference x y)).mpr
  rw [← mul_assoc, ratio_mul_difference h]
  exact (mul_le_mul_left'
    ((FractionalIdeal.coeIdeal_le_coeIdeal K).mpr Ideal.mul_le_right) (line x)).trans
      (line_den_le_one x)

theorem ratio_num_dvd {x y : K} (h : x ≠ y) : num (ratio x y) ∣ num x * den y := by
  rw [Ideal.dvd_iff_le, ← FractionalIdeal.coeIdeal_le_coeIdeal K,
    FractionalIdeal.coeIdeal_mul, num_spec, num_spec]
  have h' := mul_le_mul_left' (ratio_den h) (line (ratio x y))
  rwa [← mul_assoc, ratio_mul_difference h, FractionalIdeal.coeIdeal_mul, ← mul_assoc] at h'

theorem one_sub_ratio_num_dvd {x y : K} (h : x ≠ y) :
    num (1 - ratio x y) ∣ num y * den x := by
  rw [one_sub_ratio x y h]
  exact ratio_num_dvd h.symm

theorem ratio_den_mass {x y : K} (h : x ≠ y) :
    mass (den (ratio x y)) ≤ vol (x - y) * (mass (den x) * mass (den y)) := by
  obtain ⟨I,hi⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp (line_difference x y)
  have e := mass_scaled hi
  rw [mass_mul] at e
  have ip : 0 < mass I := by
    rw [e]
    exact mul_pos (vol_pos (sub_ne_zero.mpr h))
      (mul_pos (mass_pos (den_ne_zero x)) (mass_pos (den_ne_zero y)))
  have inz : I ≠ 0 := by
    intro hz
    simp [hz, mass] at ip
  rw [← e]
  apply mass_mono _ inz
  rw [Ideal.dvd_iff_le, ← FractionalIdeal.coeIdeal_le_coeIdeal K, hi]
  exact ratio_den h

end IdealSieve
