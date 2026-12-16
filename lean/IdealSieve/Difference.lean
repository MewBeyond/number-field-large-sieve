import IdealSieve.Grid

noncomputable section

open scoped Classical ComplexConjugate
open Finset

namespace IdealSieve

/-! ## A finite difference expansion within a grid cell -/

variable {ι : Type*} [Fintype ι] {L : ℕ}

def phasePrefix (x : ℝ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else phase (((k - 1 : ℕ) : ℝ) * x)

def increment (x : ℝ) (k : ℕ) := phasePrefix x (k + 1) - phasePrefix x k

theorem sum_increment (a : Fin L) (x : ℝ) :
    (∑ k : Fin L, if k ≤ a then increment x k.val else 0) = phase (a.val * x) := by
  change (∑ k : Fin L, if k.val ≤ a.val then increment x k.val else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ a.val then increment x k else 0),
    ← Finset.sum_filter]
  have h : (Finset.range L).filter (fun k => k ≤ a.val) = Finset.range (a.val + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h]
  unfold increment
  rw [Finset.sum_range_sub]
  simp [phasePrefix]

def weight (k : Fin L) : ℝ :=
  if k.val = 0 then 1 else 2 * Real.pi / L

theorem weight_nonneg (k : Fin L) : 0 ≤ weight k := by
  unfold weight
  split <;> positivity

theorem increment_bound {x : ℝ} (h : |x| ≤ 1 / (L : ℝ)) (k : Fin L) :
    ‖increment x k.val‖ ≤ weight k := by
  cases k with
  | mk k hk =>
    cases k with
    | zero => simp [weight, increment, phasePrefix]
    | succ j =>
      have hq : increment x (j + 1) = phase ((j : ℝ) * x) * (phase x - 1) := by
        simp only [increment, phasePrefix, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [add_mul, one_mul, phase_add, mul_sub, mul_one]
      simp only [weight, Nat.succ_ne_zero, ↓reduceIte, hq, norm_mul, norm_phase, one_mul]
      exact (norm_phase_sub_one x).trans (by
        rw [← mul_one_div]
        exact mul_le_mul_of_nonneg_left h (by positivity))

theorem sum_weight (hl : 0 < L) : ∑ k : Fin L, weight k ≤ 1 + 2 * Real.pi := by
  let k₀ : Fin L := ⟨0,hl⟩
  have hp : (0 : ℝ) < L := by exact_mod_cast hl
  calc
    _ ≤ ∑ k : Fin L, ((if k = k₀ then 1 else 0) + 2 * Real.pi / (L : ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases he : k = k₀
      · rw [he, if_pos rfl]
        exact le_add_of_nonneg_right (by positivity)
      · have hk : k.val ≠ 0 := fun h => he (Fin.ext h)
        simp [weight, hk, he]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_fin, mul_div_cancel₀ _ hp.ne', if_pos (mem_univ _)]

def gridWeight (k : Grid ι L) := ∏ j, weight (k j)

theorem gridWeight_nonneg (k : Grid ι L) : 0 ≤ gridWeight k :=
  Finset.prod_nonneg fun _ _ => weight_nonneg _

theorem sum_gridWeight (ι : Type*) [Fintype ι] (hl : 0 < L) :
    ∑ k : Grid ι L, gridWeight k ≤ (1 + 2 * Real.pi) ^ Fintype.card ι := by
  unfold gridWeight
  rw [← Fintype.prod_sum (fun _ : ι => fun k : Fin L => weight k), Finset.prod_const,
    Finset.card_univ]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => weight_nonneg _) (sum_weight hl) _

def gridIncrement (r : ι → ℝ) (k : Grid ι L) := ∏ j, increment (r j) (k j).val

theorem gridIncrement_bound {r : ι → ℝ} (h : ∀ j, |r j| ≤ 1 / (L : ℝ)) (k : Grid ι L) :
    ‖gridIncrement r k‖ ≤ gridWeight k := by
  rw [gridIncrement, norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => increment_bound (h j) _

theorem wave_residual (a : Grid ι L) (r : ι → ℝ) :
    wave a r = ∑ k : Grid ι L, if k ≤ a then gridIncrement r k else 0 := by
  unfold wave
  simp_rw [← sum_increment]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_const, gridIncrement, Pi.le_def]

def residual (b : Grid ι L) (t : ι → ℝ) (j : ι) := t j - (b j).val / (L : ℝ)

theorem wave_split (a b : Grid ι L) (t : ι → ℝ) :
    wave a t = gridWave a b * wave a (residual b t) := by
  simp only [wave, gridWave, gridChar, residual, ← Finset.prod_mul_distrib, ← phase_add,
    ← mul_add, add_sub_cancel]

variable {α : Type*}

def tailSum (s : Finset α) (a : α → Grid ι L) (c : α → ℂ) (k b : Grid ι L) : ℂ :=
  ∑ n ∈ s with k ≤ a n, c n * gridWave (a n) b

theorem wave_expansion (s : Finset α) (a : α → Grid ι L) (c : α → ℂ)
    (b : Grid ι L) (t : ι → ℝ) :
    (∑ n ∈ s, c n * wave (a n) t) =
      ∑ k, gridIncrement (residual b t) k * tailSum s a c k b := by
  simp_rw [tailSum, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro n _
  rw [wave_split _ b, wave_residual, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  split <;> ring

end IdealSieve
