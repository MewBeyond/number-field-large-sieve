import IdealSieve.Phase

noncomputable section

open scoped Classical ComplexConjugate
open Finset

namespace IdealSieve

/-! ## Fourier orthogonality on finite product grids -/

variable {ι : Type*} [Fintype ι] {L : ℕ}

def gridChar (a b : Fin L) := phase ((a.val : ℝ) * (b.val / (L : ℝ)))

theorem gridChar_ortho (a a' : Fin L) :
    (∑ b : Fin L, gridChar a b * conj (gridChar a' b)) =
      if a = a' then (L : ℂ) else 0 := by
  simp only [gridChar, ← phase_sub, ← sub_mul]
  by_cases h : a = a'
  · simp [h]
  rw [if_neg h]
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt a.isLt)
  let t := ((a.val : ℝ) - a'.val) / L
  have ht : |t| < 1 := by
    unfold t
    rw [abs_div, abs_of_pos hl, div_lt_iff₀ hl, one_mul, abs_lt]
    have h₁ : (a.val : ℝ) < L := by exact_mod_cast a.isLt
    have h₂ : (a'.val : ℝ) < L := by exact_mod_cast a'.isLt
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.val, Nat.cast_nonneg (α := ℝ) a'.val]
  have hn : t ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (fun he => h (Fin.ext (Nat.cast_injective (R := ℝ) he)))) hl.ne'
  have he : phase t ^ L = 1 := by
    rw [← phase_nat_mul]
    unfold t
    rw [mul_div_cancel₀ _ hl.ne']
    exact phase_eq_one_iff.mpr ⟨(a.val : ℤ) - a'.val, by push_cast; rfl⟩
  calc
    _ = ∑ b : Fin L, phase t ^ b.val := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← phase_nat_mul]
      unfold t
      congr 1
      ring
    _ = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun b => phase t ^ b),
        geom_sum_eq (phase_separated ht hn), he, sub_self, zero_div]

abbrev Grid (ι : Type*) (L : ℕ) := ι → Fin L

def wave (a : Grid ι L) (t : ι → ℝ) : ℂ := ∏ j, phase ((a j).val * t j)

def gridWave (a b : Grid ι L) : ℂ := ∏ j, gridChar (a j) (b j)

theorem gridWave_ortho (a c : Grid ι L) :
    (∑ b, gridWave a b * conj (gridWave c b)) =
      if a = c then (L : ℂ) ^ Fintype.card ι else 0 := by
  simp only [gridWave, map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b => gridChar (a j) b * conj (gridChar (c j) b))]
  simp_rw [gridChar_ortho]
  by_cases he : a = c
  · simp [he]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    rw [if_neg he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

variable {α : Type*}

/-- Parseval with any injectively indexed subset of the frequency box. -/
theorem grid_energy (s : Finset α) (a : α → Grid ι L) (c : α → ℂ)
    (ha : Set.InjOn a s) :
    (∑ b : Grid ι L, ‖∑ n ∈ s, c n * gridWave (a n) b‖ ^ 2) =
      (L : ℝ) ^ Fintype.card ι * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj]
  rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_comm]
  have hr (k : α) : (∑ b, c k * gridWave (a k) b *
        (conj (c n) * conj (gridWave (a n) b))) =
        c k * conj (c n) * (if a k = a n then (L : ℂ) ^ Fintype.card ι else 0) := by
    rw [← gridWave_ortho, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [hr]
  rw [Finset.sum_eq_single_of_mem n hn]
  · rw [if_pos rfl]
    ring
  · intro k hk hkn
    rw [if_neg (fun h => hkn (ha hk hn h)), mul_zero]

end IdealSieve
