import IdealSieve.Sieve
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Balancing arbitrary archimedean radii -/

open NumberField.Units.dirichletUnitTheorem

theorem log_cover (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : logSpace K, ∃ u : (𝓞 K)ˣ,
      ‖x - Units.logEmbedding K (Additive.ofMul u)‖ ≤ C := by
  let b := Module.Basis.ofZLatticeBasis ℝ (Units.unitLattice K) (Units.basisUnitLattice K)
  obtain ⟨C,hC⟩ := (ZSpan.fundamentalDomain_isBounded b).exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have h : (ZSpan.floor b x).val ∈ Units.unitLattice K := by
    have he := Module.Basis.ofZLatticeBasis_span ℝ (Units.unitLattice K)
      (Units.basisUnitLattice K)
    exact he ▸ (ZSpan.floor b x).property
  obtain ⟨a,_,ha⟩ := Submodule.mem_map.mp h
  change Units.logEmbedding K (Additive.ofMul a.toMul) = _ at ha
  refine ⟨a.toMul, ?_⟩
  rw [ha, ← ZSpan.fract_apply]
  exact (hC _ (ZSpan.fract_mem_fundamentalDomain _ _)).trans (le_max_left _ _)

theorem log_cover_all (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : InfinitePlace K → ℝ, ∑ v, x v = 0 →
      ∃ u : (𝓞 K)ˣ, ∀ v : InfinitePlace K, |x v - v.mult * Real.log (v (u : K))| ≤ C := by
  obtain ⟨C,hC,h⟩ := log_cover K
  let ι := {v : InfinitePlace K // v ≠ w₀}
  refine ⟨max C (Fintype.card ι • C), hC.trans (le_max_left _ _), ?_⟩
  intro x hx
  obtain ⟨u,hu⟩ := h (fun v => x v.val)
  let f := fun v : InfinitePlace K => x v - v.mult * Real.log (v (u : K))
  have hf (v : ι) : |f v.val| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm ((fun v : ι => x v.val) -
      Units.logEmbedding K (Additive.ofMul u)) v).trans hu
  refine ⟨u, fun v => ?_⟩
  by_cases hv : v = w₀
  · subst v
    have hs : ∑ v, f v = 0 := by
      simp only [f, Finset.sum_sub_distrib, hx, Units.sum_mult_mul_log, sub_self]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, add_eq_zero_iff_eq_neg] at hs
    change |f w₀| ≤ _
    rw [hs, abs_neg]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (le_max_right _ _)
    simpa only [Finset.card_univ] using Finset.sum_le_card_nsmul Finset.univ
      (fun v : ι => |f v.val|) C (fun v _ => hf v)
  · exact (hf ⟨v,hv⟩).trans (le_max_left _ _)

def content (r : InfinitePlace K → ℝ) : ℝ := ∏ v, (r v) ^ v.mult

theorem balance (K : Type*) [Field K] [NumberField K] :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ r : InfinitePlace K → ℝ, (∀ v, 0 < r v) → 1 ≤ content r →
      ∃ u : (𝓞 K)ˣ, ∀ v : InfinitePlace K, v (u : K) * r v ≤ D * radius K (content r) := by
  obtain ⟨C,hC,h⟩ := log_cover_all K
  refine ⟨Real.exp C, Real.one_le_exp_iff.mpr hC, ?_⟩
  intro r hr hN
  let R := radius K (content r)
  have hR : 0 < R := zero_lt_one.trans_le (radius_one_le K hN)
  let x := fun v : InfinitePlace K => (v.mult : ℝ) * (Real.log R - Real.log (r v))
  have hx : ∑ v, x v = 0 := by
    have ha : ∑ v, (v.mult : ℝ) * Real.log (r v) = Real.log (content r) := by
      rw [content, Real.log_prod _ _ (fun v _ => (pow_pos (hr v) _).ne')]
      simp only [Real.log_pow]
    simp only [x, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha,
      ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    change (deg K : ℝ) * _ - _ = _
    rw [← Real.log_pow, show R ^ deg K = content r from radius_pow K (zero_le_one.trans hN),
      sub_self]
  obtain ⟨u,hu⟩ := h x hx
  refine ⟨u, fun v => ?_⟩
  have hu' := Units.pos_at_place u v
  apply (Real.log_le_log_iff (mul_pos hu' (hr v)) (mul_pos (Real.exp_pos C) hR)).mp
  rw [Real.log_mul hu'.ne' (hr v).ne', Real.log_mul (Real.exp_pos C).ne' hR.ne',
    Real.log_exp]
  have hv := (abs_le.mp (hu v)).1
  unfold x at hv
  have hm : (1 : ℝ) ≤ v.mult := by
    exact_mod_cast (show 1 ≤ v.mult from InfinitePlace.mult_pos)
  have h₀ := le_mul_of_one_le_right hC hm
  change _ ≤ C + Real.log R
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hm)
  linarith

end IdealSieve
