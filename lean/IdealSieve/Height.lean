import IdealSieve.Joint

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Archimedean weights and the relative multiplicative height -/

def deg (K : Type*) [Field K] [NumberField K] := Module.finrank ℚ K

theorem deg_pos (K : Type*) [Field K] [NumberField K] : 0 < deg K :=
  Module.finrank_pos

omit [NumberField K] in
theorem place_nonneg (v : InfinitePlace K) (x : K) : 0 ≤ v x := by
  rw [← v.norm_embedding_eq]
  exact norm_nonneg _

theorem places_prod_le {L : ℝ} {g : InfinitePlace K → ℝ}
    (hg : ∀ v, 0 ≤ g v) (h : ∀ v, g v ≤ L) :
    (∏ v, g v ^ v.mult) ≤ L ^ deg K := by
  calc
    _ ≤ ∏ v : InfinitePlace K, L ^ v.mult :=
      Finset.prod_le_prod (fun v _ => pow_nonneg (hg v) _)
        fun v _ => pow_le_pow_left₀ (hg v) (h v) _
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, deg]

theorem vol_le {x : K} {L : ℝ} (h : ∀ v : InfinitePlace K, v x ≤ L) :
    vol x ≤ L ^ deg K := by
  rw [vol_prod]
  exact places_prod_le (fun v => place_nonneg v x) h

theorem vol_scaled_le {x : K} {L T : ℝ} (ht : 0 ≤ T)
    (h : ∀ v : InfinitePlace K, v x * T ≤ L) :
    vol x * T ^ deg K ≤ L ^ deg K := by
  have hv := places_prod_le (fun v => mul_nonneg (place_nonneg v x) ht) h
  simpa only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, vol_prod,
    InfinitePlace.sum_mult_eq, deg] using hv

/-- Multiplicative height relative to the base field. -/
def height (z : K) :=
  mass (den z) * ∏ v : InfinitePlace K, max 1 (v z) ^ v.mult

theorem height_pos (z : K) : 0 < height z :=
  mul_pos (mass_pos (den_ne_zero z)) (Finset.prod_pos fun _ _ =>
    pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _)

theorem vol_height_le (z : K) : mass (den z) * vol z ≤ height z := by
  rw [vol_prod, height]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
  exact Finset.prod_le_prod (fun v _ => pow_nonneg (place_nonneg v z) _)
    fun v _ => pow_le_pow_left₀ (place_nonneg v z) (le_max_right _ _) _

theorem ratio_height_lower {x y : K} (h : x ≠ y) :
    mass (den (ratio x y)) * vol x ≤ height (ratio x y) * vol (x - y) := by
  apply (div_le_iff₀ (vol_pos (sub_ne_zero.mpr h))).mp
  rw [mul_div_assoc, ← vol_div]
  exact vol_height_le _

theorem arch_ratio {x y : K} (h : x ≠ y) :
    vol (x - y) * (∏ v : InfinitePlace K, max 1 (v (ratio x y)) ^ v.mult) =
      ∏ v : InfinitePlace K, max (v (x - y)) (v x) ^ v.mult := by
  rw [vol_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  have hp : 0 < v (x - y) := InfinitePlace.pos_iff.mpr (sub_ne_zero.mpr h)
  have hr : v (ratio x y) = v x / v (x - y) := by
    simp only [ratio, ← InfinitePlace.norm_embedding_eq, map_div₀]
  rw [← mul_pow, mul_max_of_nonneg _ _ hp.le, mul_one, hr, mul_div_cancel₀ _ hp.ne']

theorem ratio_height_upper {x y : K} {L B : ℝ} (h : x ≠ y)
    (hx : ∀ v : InfinitePlace K, v x ≤ L)
    (hd : ∀ v : InfinitePlace K, v (x - y) ≤ L)
    (bx : mass (den x) ≤ B) (by' : mass (den y) ≤ B) :
    height (ratio x y) ≤ L ^ deg K * B ^ 2 := by
  have hh := places_prod_le (g := fun v => max (v (x - y)) (v x))
    (fun v => le_max_of_le_right (place_nonneg v x)) (fun v => max_le (hd v) (hx v))
  have hp := (mass_nonneg (den x)).trans bx
  have hxy := mul_le_mul bx by' (mass_nonneg _) hp
  rw [← arch_ratio h] at hh
  unfold height
  apply (mul_le_mul_of_nonneg_right (ratio_den_mass h)
    (Finset.prod_nonneg fun _ _ => pow_nonneg (le_max_of_le_left zero_le_one) _)).trans
  rw [mul_right_comm, sq]
  exact mul_le_mul hh hxy (mul_nonneg (mass_nonneg _) (mass_nonneg _))
    (le_trans (mul_nonneg (vol_pos (sub_ne_zero.mpr h)).le
      (Finset.prod_nonneg fun _ _ => pow_nonneg (le_max_of_le_left zero_le_one) _)) hh)

theorem anchor_bound {y : K} {L B : ℝ} (hy : y ≠ 0)
    (hv : ∀ v : InfinitePlace K, v y ≤ L) (hb : mass (den y) ≤ B) :
    mass (num y) * mass (den y) ≤ L ^ deg K * B ^ 2 := by
  rw [mass_num, mul_assoc, ← sq]
  exact mul_le_mul (vol_le hv) (pow_le_pow_left₀ (mass_nonneg _) hb 2) (sq_nonneg _)
    ((vol_pos hy).le.trans (vol_le hv))

/-- The product of the two denominator norms is the only size constraint here. -/
theorem ratio_saving {x y : K} {L T U : ℝ} (h : x ≠ y) (ht : 0 ≤ T)
    (hc : ∀ v : InfinitePlace K, v (x - y) * T ≤ L)
    (hu : mass (den x) * supportMass (den x) * U ≤ T ^ deg K) :
    mass (den (ratio x y)) * mass (num x) * supportMass (den x) * U ≤
      L ^ deg K * height (ratio x y) := by
  rw [mass_num]
  calc
    _ = (mass (den (ratio x y)) * vol x) *
        (mass (den x) * supportMass (den x) * U) := by ring
    _ ≤ (mass (den (ratio x y)) * vol x) * T ^ deg K :=
      mul_le_mul_of_nonneg_left hu (mul_nonneg (mass_nonneg _) (by
        rw [vol_prod]
        exact Finset.prod_nonneg fun _ _ => pow_nonneg (place_nonneg _ _) _))
    _ ≤ height (ratio x y) * vol (x - y) * T ^ deg K :=
      mul_le_mul_of_nonneg_right (ratio_height_lower h) (pow_nonneg ht _)
    _ ≤ _ := by
      rw [mul_assoc, mul_comm (L ^ deg K)]
      exact mul_le_mul_of_nonneg_left (vol_scaled_le ht hc) (height_pos _).le

end IdealSieve
