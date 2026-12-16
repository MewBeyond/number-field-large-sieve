import IdealSieve.Balance

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## The contragredient change on frequencies -/

def rect (w : Centre K) (r : InfinitePlace K → ℝ) : Finset (𝓞 K) :=
  ((bounded_integer_finite K (∑ v, (|r v| + ‖w v‖))).toFinset).filter fun n =>
    ∀ v : InfinitePlace K, ‖v.embedding (n : K) - w v‖ ≤ r v

@[simp] theorem mem_rect {w : Centre K} {r : InfinitePlace K → ℝ} {n : 𝓞 K} :
    n ∈ rect w r ↔ ∀ v : InfinitePlace K, ‖v.embedding (n : K) - w v‖ ≤ r v := by
  rw [rect, Finset.mem_filter, Set.Finite.mem_toFinset]
  refine and_iff_right_of_imp fun h v => ?_
  rw [← v.norm_embedding_eq]
  apply (norm_le_norm_sub_add _ (w v)).trans
  apply (add_le_add_right ((h v).trans (le_abs_self _)) _).trans
  exact Finset.single_le_sum (f := fun i => |r i| + ‖w i‖)
    (fun _ _ => add_nonneg (abs_nonneg _) (norm_nonneg _)) (Finset.mem_univ _)

theorem conductor_unit (u : (𝓞 K)ˣ) (α : Freq K) :
    conductor (u • α) = conductor α := by
  ext b
  rw [mem_conductor, mem_conductor, _root_.Units.smul_def, smul_comm b,
    ← _root_.Units.smul_def]
  exact smul_eq_zero_iff_eq u

theorem character_unit (u : (𝓞 K)ˣ) (α : Freq K) (n : 𝓞 K) :
    character (u⁻¹ • α) (u • n) = character α n := by
  have aux (β : Freq K) : character (u • β) n = character β (u • n) := by
    obtain ⟨x,rfl⟩ := project_surjective β
    rw [_root_.Units.smul_def, ← map_smul, character_project, character_project,
      _root_.Units.smul_def, smul_eq_mul, Algebra.smul_def]
    change phase _ = phase (Algebra.trace ℚ K (x * ((u : K) * (n : K))))
    congr 3
    ring
  rw [← aux, smul_inv_smul]

omit [NumberField K] in
theorem energy_unit (u : (𝓞 K)ˣ) (s : Finset (𝓞 K)) (c : 𝓞 K → ℂ) :
    energy (s.image (u • ·)) (fun n => c (u⁻¹ • n)) = energy s c := by
  rw [energy, Finset.sum_image (MulAction.injective u).injOn]
  simp only [inv_smul_smul, energy]

theorem transform_unit (u : (𝓞 K)ˣ) (s : Finset (𝓞 K)) (c : 𝓞 K → ℂ) (α : Freq K) :
    transform (s.image (u • ·)) (fun n => c (u⁻¹ • n)) (u⁻¹ • α) = transform s c α := by
  rw [transform, Finset.sum_image (MulAction.injective u).injOn]
  simp only [inv_smul_smul, transform, character_unit]

theorem rect_into_box {r : InfinitePlace K → ℝ} (hN : 1 ≤ content r)
    {D : ℝ} (hd : 1 ≤ D) {u : (𝓞 K)ˣ}
    (hu : ∀ v : InfinitePlace K, v (u : K) * r v ≤ D * radius K (content r)) (w : Centre K) :
    (rect w r).image (u • ·) ⊆
      box (fun v : InfinitePlace K => v.embedding (u : K) * w v) (D ^ deg K * content r) := by
  have hm := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := deg K) hd) hN
  have hx : D * radius K (content r) ≤ radius K (D ^ deg K * content r) := by
    apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (zero_le_one.trans (radius_one_le K hm))
    rw [mul_pow, radius_pow K (zero_le_one.trans hN), radius_pow K (zero_le_one.trans hm)]
  intro n hn
  obtain ⟨m,hm',rfl⟩ := Finset.mem_image.mp hn
  apply mem_box.mpr
  intro v
  change ‖v.embedding ((u : K) * (m : K)) - v.embedding (u : K) * w v‖ ≤ _
  rw [map_mul, ← mul_sub, norm_mul, v.norm_embedding_eq]
  exact (mul_le_mul_of_nonneg_left (mem_rect.mp hm' v) (place_nonneg _ _)).trans
    ((hu v).trans hx)

end IdealSieve
