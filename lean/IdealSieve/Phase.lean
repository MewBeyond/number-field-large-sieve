import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

noncomputable section

open scoped Classical ComplexConjugate
open Finset

namespace IdealSieve

/-! ## The additive exponential -/

def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I))

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

@[simp] theorem phase_int (n : ℤ) : phase (n : ℝ) = 1 := by
  rw [phase, Complex.ofReal_intCast, Complex.exp_int_mul_two_pi_mul_I]

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  rw [phase, phase, ← Complex.exp_conj]
  simp [map_ofNat]

theorem phase_sub (x y : ℝ) : phase (x - y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

theorem phase_nat_mul (m : ℕ) (x : ℝ) : phase (m * x) = phase x ^ m := by
  rw [phase, phase, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc,
    Complex.exp_nat_mul]

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  convert Complex.norm_exp_ofReal_mul_I (x * (2 * Real.pi)) using 3
  push_cast
  ring

theorem phase_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  simp only [phase, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

theorem phase_eq_one_iff {x : ℝ} : phase x = 1 ↔ ∃ n : ℤ, x = n := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hx
    have hnz : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    refine ⟨n, Complex.ofReal_injective ?_⟩
    rw [Complex.ofReal_intCast]
    exact mul_right_cancel₀ hnz hn
  · rintro ⟨n,rfl⟩
    exact phase_int n

theorem phase_separated {x : ℝ} (ha : |x| < 1) (hn : x ≠ 0) : phase x ≠ 1 := by
  intro h
  obtain ⟨n,rfl⟩ := phase_eq_one_iff.mp h
  have h' : |n| < 1 := by exact_mod_cast ha
  have hz : n = 0 := by rw [abs_lt] at h'; omega
  exact hn (by simp [hz])

theorem norm_phase_sub_one (x : ℝ) : ‖phase x - 1‖ ≤ 2 * Real.pi * |x| := by
  have h₁ : phase x - 1 = phase (x / 2) * (phase (x / 2) - phase (-(x / 2))) := by
    rw [mul_sub, ← phase_add, ← phase_add, add_neg_cancel, phase_zero, add_halves]
  have h₂ : phase (x / 2) - phase (-(x / 2)) =
      2 * (Real.sin (Real.pi * x) : ℂ) * Complex.I := by
    have h : ∀ t : ℝ, phase (t / 2) =
        Complex.exp ((↑(Real.pi * t) : ℂ) * Complex.I) := by
      intro t
      unfold phase
      congr 1
      push_cast
      ring
    rw [← neg_div, h, h, Complex.exp_mul_I, Complex.exp_mul_I,
      mul_neg, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  rw [h₁, h₂, norm_mul, norm_phase, one_mul, norm_mul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 from by norm_num]
  have h := Real.abs_sin_le_abs (x := Real.pi * x)
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end IdealSieve
