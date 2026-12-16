import IdealSieve.Difference

noncomputable section

open scoped Classical ComplexConjugate
open Finset

namespace IdealSieve

/-! ## Sampling with a bounded number of points per cell -/

theorem weighted_sum_sq {κ : Type*} [Fintype κ] (w : κ → ℝ) (g f : κ → ℂ)
    (hw : ∀ k, 0 ≤ w k) (hg : ∀ k, ‖g k‖ ≤ w k) :
    ‖∑ k, g k * f k‖ ^ 2 ≤ (∑ k, w k) * ∑ k, w k * ‖f k‖ ^ 2 := by
  have h : ‖∑ k, g k * f k‖ ≤ ∑ k, w k * ‖f k‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hg k) (norm_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun k _ => hw k)
    (fun k _ => mul_nonneg (hw k) (sq_nonneg _)) (fun k _ => by ring)

variable {ι α β : Type*} [Fintype ι] {L M : ℕ}

theorem tail_energy (s : Finset α) (a : α → Grid ι L) (c : α → ℂ)
    (ha : Set.InjOn a s) (k : Grid ι L) :
    (∑ b, ‖tailSum s a c k b‖ ^ 2) ≤ (L : ℝ) ^ Fintype.card ι * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  unfold tailSum
  rw [grid_energy _ _ _ (ha.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)) (by positivity)

theorem sum_on_cells {κ : Type*} [Fintype κ] [DecidableEq κ]
    (t : Finset β) (b : β → κ) (f : κ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hb : ∀ i, (t.filter fun x => b x = i).card ≤ M) :
    (∑ x ∈ t, f (b x)) ≤ (M : ℝ) * ∑ i, f i := by
  rw [← Finset.sum_fiberwise_of_maps_to' (fun x (_ : x ∈ t) => Finset.mem_univ (b x)) f,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb i)) (hf i)

def sampleFactor (d : ℕ) := ((1 + 2 * Real.pi) ^ d) ^ 2

theorem sampleFactor_pos (d : ℕ) : 0 < sampleFactor d := by
  unfold sampleFactor
  positivity

theorem sampled_energy (hl : 0 < L) (s : Finset α) (a : α → Grid ι L) (c : α → ℂ)
    (ha : Set.InjOn a s) (t : Finset β) (p : β → ι → ℝ) (b : β → Grid ι L)
    (hp : ∀ x ∈ t, ∀ j, |residual (b x) (p x) j| ≤ 1 / (L : ℝ))
    (hb : ∀ i, (t.filter fun x => b x = i).card ≤ M) :
    (∑ x ∈ t, ‖∑ n ∈ s, c n * wave (a n) (p x)‖ ^ 2) ≤
      sampleFactor (Fintype.card ι) * M * (L : ℝ) ^ Fintype.card ι *
        ∑ n ∈ s, ‖c n‖ ^ 2 := by
  let E := ∑ n ∈ s, ‖c n‖ ^ 2
  let U := (L : ℝ) ^ Fintype.card ι * E
  let S := ∑ k : Grid ι L, gridWeight k
  let G (k : Grid ι L) (i : Grid ι L) := ‖tailSum s a c k i‖ ^ 2
  have hu : 0 ≤ U := by unfold U E; positivity
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => gridWeight_nonneg _
  have htail (k : Grid ι L) : (∑ x ∈ t, G k (b x)) ≤ M * U :=
    (sum_on_cells t b (G k) (fun _ => sq_nonneg _) hb).trans
      (mul_le_mul_of_nonneg_left (tail_energy s a c ha k) (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ x ∈ t, S * ∑ k, gridWeight k * G k (b x) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [wave_expansion s a c (b x)]
      exact weighted_sum_sq gridWeight _ _ gridWeight_nonneg (gridIncrement_bound (hp x hx))
    _ = S * ∑ k, gridWeight k * ∑ x ∈ t, G k (b x) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ S * ∑ k : Grid ι L, gridWeight k * (M * U) := by
      apply mul_le_mul_of_nonneg_left _ hs
      exact Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (htail k) (gridWeight_nonneg k)
    _ = S ^ 2 * (M * U) := by rw [← Finset.sum_mul]; change S * (S * _) = _; ring
    _ ≤ sampleFactor (Fintype.card ι) * (M * U) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs (sum_gridWeight ι hl) 2)
        (mul_nonneg (Nat.cast_nonneg _) hu)
    _ = _ := by unfold U E; ring

/-- Left endpoints of half-open grid cells. -/
def locate (hl : 0 < L) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) : Fin L :=
  ⟨⌊x * L⌋₊, (Nat.floor_lt (mul_nonneg hx.1 (Nat.cast_nonneg _))).mpr
    (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hl) hx.2)⟩

theorem locate_bounds (hl : 0 < L) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    x - (locate hl x hx).val / (L : ℝ) ∈ Set.Ico (0 : ℝ) (1 / L) := by
  have hp : (0 : ℝ) < L := Nat.cast_pos.mpr hl
  change x - (⌊x * L⌋₊ : ℝ) / L ∈ _
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hx.1 hp.le)))
  · rw [← mul_lt_mul_iff_left₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne',
      div_mul_cancel₀ _ hp.ne', sub_lt_iff_lt_add]
    rw [add_comm]
    exact Nat.lt_floor_add_one _

theorem diff_in_cell {x y r t : ℝ} (hx : x - t ∈ Set.Ico (0 : ℝ) r)
    (hy : y - t ∈ Set.Ico (0 : ℝ) r) :
    |x - y| ≤ r := by
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

end IdealSieve
