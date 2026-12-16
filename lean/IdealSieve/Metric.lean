import IdealSieve.Torus

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Estimates in the two coordinate systems -/

def frame (K : Type*) [Field K] [NumberField K] : ℝ :=
  1 + ∑ v : InfinitePlace K, ∑ i, v (dual K i)

theorem frame_ge_one (K : Type*) [Field K] [NumberField K] : 1 ≤ frame K :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun v _ =>
    Finset.sum_nonneg fun i _ => place_nonneg v (dual K i))

theorem frame_le (v : InfinitePlace K) : ∑ i, v (dual K i) ≤ frame K := by
  apply le_add_of_nonneg_of_le zero_le_one
  exact Finset.single_le_sum (f := fun w : InfinitePlace K => ∑ i, w (dual K i))
    (fun w _ => Finset.sum_nonneg fun i _ => place_nonneg w _) (Finset.mem_univ v)

theorem arch_from_coords {x : K} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, |(coords K x i : ℝ)| ≤ t) (v : InfinitePlace K) :
    v x ≤ frame K * t := by
  rw [← v.norm_embedding_eq]
  conv_lhs => rw [← coords_reconstruct x]
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (frame_le v) ht)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Rat.smul_def, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast,
    v.norm_embedding_eq, mul_comm]
  exact mul_le_mul_of_nonneg_left (h i) (place_nonneg _ _)

theorem arch_reduced (α : Freq K) (v : InfinitePlace K) : v (reduced α) ≤ frame K := by
  simpa only [mul_one] using
    arch_from_coords (x := reduced α) zero_le_one (fun i => by
      change |point α i| ≤ 1
      rw [abs_of_nonneg (point_mem α i).1]
      exact (point_mem α i).2.le) v

theorem arch_point_difference {α β : Freq K} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, |point α i - point β i| ≤ t) (v : InfinitePlace K) :
    v (reduced α - reduced β) ≤ frame K * t := by
  apply arch_from_coords ht _ v
  intro i
  rw [map_sub, Pi.sub_apply, Rat.cast_sub]
  exact h i

theorem trace_bound {x y : K} {t : ℝ} (h : ∀ v : InfinitePlace K, v x ≤ t) :
    |(Algebra.trace ℚ K (y * x) : ℝ)| ≤ (∑ σ : K →ₐ[ℚ] ℂ, ‖σ y‖) * t := by
  rw [← Complex.norm_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings ℂ, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro σ _
  rw [map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (h (InfinitePlace.mk σ.toRingHom)) (norm_nonneg _)

def traceSize (K : Type*) [Field K] [NumberField K] : ℝ :=
  1 + ∑ i, ∑ σ : K →ₐ[ℚ] ℂ, ‖σ (dual K i)‖

theorem traceSize_ge_one (K : Type*) [Field K] [NumberField K] : 1 ≤ traceSize K :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem integer_coord_bound {n : 𝓞 K} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ v : InfinitePlace K, v (n : K) ≤ t) (i : Index K) :
    |(integralCoords K n i : ℝ)| ≤ traceSize K * t := by
  have he := trace_bound (y := dual K i) h
  rw [← integralCoords_trace, Rat.cast_intCast] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ ht
  apply le_add_of_nonneg_of_le zero_le_one
  exact Finset.single_le_sum (f := fun j => ∑ σ : K →ₐ[ℚ] ℂ, ‖σ (dual K j)‖)
    (fun j _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

omit [NumberField K] in
theorem place_mul (v : InfinitePlace K) (x y : K) : v (x * y) = v x * v y := by
  rw [← v.norm_embedding_eq, map_mul, norm_mul, v.norm_embedding_eq, v.norm_embedding_eq]

omit [NumberField K] in
theorem place_add_le (v : InfinitePlace K) (x y : K) : v (x + y) ≤ v x + v y := by
  rw [← v.norm_embedding_eq, ← v.norm_embedding_eq, ← v.norm_embedding_eq, map_add]
  exact norm_add_le _ _

omit [NumberField K] in
theorem place_nat (v : InfinitePlace K) (a : ℕ) : v (a : K) = a := by
  rw [← v.norm_embedding_eq, map_natCast, norm_natCast]

omit [NumberField K] in
theorem place_near {x y : K} {v : InfinitePlace K} {w : ℂ} {R : ℝ}
    (hx : ‖v.embedding x - w‖ ≤ R) (hy : ‖v.embedding y - w‖ ≤ R) :
    v (x - y) ≤ 2 * R := by
  rw [← v.norm_embedding_eq, map_sub, ← sub_sub_sub_cancel_right _ _ w, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

/-- A simultaneous radius with field-degree power equal to the volume parameter. -/
def radius (K : Type*) [Field K] [NumberField K] (X : ℝ) := X ^ (deg K : ℝ)⁻¹

theorem radius_one_le (K : Type*) [Field K] [NumberField K] {X : ℝ} (hx : 1 ≤ X) :
    1 ≤ radius K X := Real.one_le_rpow hx (by positivity)

theorem radius_pow (K : Type*) [Field K] [NumberField K] {X : ℝ} (hx : 0 ≤ X) :
    radius K X ^ deg K = X := by
  exact Real.rpow_inv_natCast_pow hx (deg_pos K).ne'

theorem radius_pos (K : Type*) [Field K] [NumberField K] {X : ℝ} (hx : 0 < X) :
    0 < radius K X := Real.rpow_pos_of_pos hx _

end IdealSieve
