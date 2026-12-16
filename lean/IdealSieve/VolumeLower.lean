import IdealSieve.Discs

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## A large coordinate cube in the centred archimedean box -/

def basisSize (K : Type*) [Field K] [NumberField K] :=
  1 + ∑ v : InfinitePlace K, ∑ i, v (integralBasis K i)

theorem basisSize_pos (K : Type*) [Field K] [NumberField K] : 0 < basisSize K :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun v _ =>
    Finset.sum_nonneg fun _ _ => place_nonneg v _)

theorem zero_in_disc {N : ℝ} (hn : 1 ≤ N) : 0 ∈ disc K N := by
  apply mem_box.mpr
  intro v
  simpa using zero_le_one.trans (radius_one_le K hn)

theorem small_coords_in_disc {N : ℝ} (hn : 1 ≤ N) {n : 𝓞 K}
    (h : ∀ i, |(integralCoords K n i : ℝ)| ≤ radius K N / basisSize K) :
    n ∈ disc K N := by
  have hp := basisSize_pos K
  have ht := zero_lt_one.trans_le (radius_one_le K hn)
  apply mem_box.mpr
  intro v
  have hb : ∑ i, v (integralBasis K i) ≤ basisSize K := by
    apply le_add_of_nonneg_of_le zero_le_one
    exact Finset.single_le_sum (f := fun w : InfinitePlace K => ∑ i, w (integralBasis K i))
      (fun w _ => Finset.sum_nonneg fun i _ => place_nonneg w _) (Finset.mem_univ v)
  simp only [Pi.zero_apply, sub_zero]
  conv_lhs => rw [← integralCoords_reconstruct n]
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, radius K N / basisSize K * v (integralBasis K i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Rat.smul_def, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast,
        Rat.cast_intCast, v.norm_embedding_eq]
      exact mul_le_mul_of_nonneg_right (h i) (place_nonneg _ _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (div_mul_cancel₀ _ hp.ne').le

theorem disc_lower (K : Type*) [Field K] [NumberField K] :
    ∃ a : ℝ, 0 < a ∧ ∀ N : ℝ, 1 ≤ N → a * N ≤ (disc K N).card := by
  have hp := basisSize_pos K
  refine ⟨(1 / basisSize K) ^ deg K, by positivity, fun N hn => ?_⟩
  have ht := zero_lt_one.trans_le (radius_one_le K hn)
  let t := radius K N / basisSize K
  have ht' : 0 ≤ t := (div_pos ht hp).le
  let L := ⌊t⌋₊ + 1
  let f := fun x : Index K → Fin L => (integralCoords K).symm fun i => ((x i).val : ℤ)
  have hf : Function.Injective f := by
    intro x y h
    have he := (integralCoords K).symm.injective h
    funext i
    exact Fin.ext (Int.ofNat_inj.mp (congrFun he i))
  have hm (x : Index K → Fin L) : f x ∈ disc K N := by
    apply small_coords_in_disc hn
    intro i
    rw [show integralCoords K (f x) = _ from (integralCoords K).apply_symm_apply _,
      Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    have hx : (x i).val ≤ ⌊t⌋₊ := Nat.lt_succ_iff.mp (x i).isLt
    exact (Nat.cast_le.mpr hx).trans (Nat.floor_le ht')
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ) (t := disc K N) f
    (fun x _ => hm x) hf.injOn
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_index] at hc
  have hr : t ≤ L := by
    rw [show L = ⌊t⌋₊ + 1 from rfl, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one t).le
  calc
    _ = t ^ deg K := by
      rw [show t = 1 / basisSize K * radius K N by unfold t; ring, mul_pow,
        radius_pow K (zero_le_one.trans hn)]
    _ ≤ (L : ℝ) ^ deg K := pow_le_pow_left₀ ht' hr _
    _ ≤ _ := by exact_mod_cast hc

end IdealSieve
