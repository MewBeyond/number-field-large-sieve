import IdealSieve.FiniteContact

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Absolute logarithmic normalization at all places -/

def absoluteLog (x : K) : ℝ :=
  ((∑ᶠ w : FinitePlace K, Real.log (max 1 (w x))) +
    ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 ‖v.embedding x‖)) /
      (Module.finrank ℚ K : ℝ)

theorem finite_log {x : K} (hx : x ≠ 0) :
    (∑ᶠ w : FinitePlace K, Real.log (max 1 (w x))) = Real.log (mass (den x)) := by
  let s := (FinitePlace.mulSupport_finite hx).toFinset
  have h (w : FinitePlace K) (hw : w ∉ s) : max 1 (w x) = 1 := by
    have he : w x = 1 := not_ne_iff.mp (mt ((FinitePlace.mulSupport_finite hx).mem_toFinset).mpr hw)
    rw [he, max_self]
  have hp : Function.mulSupport (fun w : FinitePlace K => max 1 (w x)) ⊆ (s : Set _) :=
    fun w hw => by_contra fun hn => hw (h w hn)
  have hl : Function.support (fun w : FinitePlace K => Real.log (max 1 (w x))) ⊆ (s : Set _) :=
    fun w hw => by_contra fun hn => hw ((congrArg Real.log (h w hn)).trans Real.log_one)
  rw [← den_product hx, finprod_eq_prod_of_mulSupport_subset _ hp,
    Real.log_prod _ _ (fun _ _ => (zero_lt_one.trans_le (le_max_left _ _)).ne'),
    finsum_eq_sum_of_support_subset _ hl]

theorem absoluteLog_eq {x : K} (hx : x ≠ 0) :
    absoluteLog x = Real.log (height x) / deg K := by
  have h (v : InfinitePlace K) : 0 < max 1 (v x) ^ v.mult :=
    pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  rw [absoluteLog, height, finite_log hx, Real.log_mul (mass_pos (den_ne_zero x)).ne'
    (Finset.prod_pos (fun v _ => h v)).ne', Real.log_prod _ _ (fun v _ => (h v).ne')]
  simp only [Real.log_pow, InfinitePlace.norm_embedding_eq, deg]

theorem log_conversion {m : ℕ} {z : Fin m → K} (h₀ : ∀ i, z i ≠ 0)
    (h₁ : ∀ i, z i ≠ 1) (τ : ℝ) {C : ℝ} (hc : 0 < C) :
    ((1 - τ) * ∑ i, absoluteLog (z i) ≤
      (∑ᶠ w : FinitePlace K, placeStep z w) / deg K + Real.log C / deg K) ↔
    ((∏ i, height (z i)) ≤ C * mass (joint z) * ∏ i, height (z i) ^ τ) := by
  have hd : (0 : ℝ) < deg K := Nat.cast_pos.mpr (deg_pos K)
  have hj : 0 < mass (joint z) := supportMass_pos _
  have hp : 0 < ∏ i, height (z i) := Finset.prod_pos (fun _ _ => height_pos _)
  have ht (i) : 0 < height (z i) ^ τ := Real.rpow_pos_of_pos (height_pos _) _
  have ht' : 0 < ∏ i, height (z i) ^ τ := Finset.prod_pos (fun i _ => ht i)
  simp_rw [fun i => absoluteLog_eq (h₀ i)]
  rw [← joint_by_places h₀ h₁, ← Finset.sum_div, ← mul_div_assoc, ← add_div,
    div_le_div_iff_of_pos_right hd, ← Real.log_le_log_iff hp (mul_pos (mul_pos hc hj) ht'),
    Real.log_mul (mul_pos hc hj).ne' ht'.ne', Real.log_mul hc.ne' hj.ne',
    Real.log_prod _ _ (fun _ _ => (height_pos _).ne'), Real.log_prod _ _ (fun i _ => (ht i).ne')]
  simp_rw [fun i => Real.log_rpow (height_pos (z i)) τ]
  rw [← Finset.mul_sum, sub_mul, one_mul]
  constructor <;> intro h <;> linarith

end IdealSieve
