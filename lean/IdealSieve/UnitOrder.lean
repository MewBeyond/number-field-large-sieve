import IdealSieve.Discs

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## The element multiplicity is two, four or six -/

variable [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K]

theorem mass_two (K : Type*) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [IsTotallyComplex K] : mass (principal (2 : 𝓞 K)) = 4 := by
  let v : InfinitePlace K := Classical.arbitrary _
  have h : ((2 : 𝓞 K) : K) = (↑(2 : ℕ) : K) := by
    change algebraMap (𝓞 K) K 2 = _
    rw [map_ofNat]
    norm_num
  rw [principal_mass, h, quadratic_vol v, place_nat]
  norm_num

omit [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K] in
theorem unit_mass (u : (𝓞 K)ˣ) : mass (principal u.val) = 1 := by
  rw [principal, Ideal.span_singleton_eq_top.mpr u.isUnit, ← Ideal.one_eq_top, mass_one]

theorem mass_two_le {x : 𝓞 K} (hx : x ≠ 0) (h : 2 ∣ x) : 4 ≤ mass (principal x) := by
  rw [← mass_two K]
  exact mass_mono (Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr h))
    (principal_ne_zero hx)

theorem unit_same_mod_two (u v : (𝓞 K)ˣ) (h : 2 ∣ u.val - v.val) :
    u = v ∨ u = -v := by
  by_contra! h'
  have h₁ := mass_two_le (sub_ne_zero.mpr (mt _root_.Units.ext h'.1)) h
  have h₂ : 2 ∣ u.val + v.val := by
    rw [show u.val + v.val = u.val - v.val + 2 * v.val by ring]
    exact dvd_add h (dvd_mul_right _ _)
  have h₃ := mass_two_le (mt eq_neg_of_add_eq_zero_left (fun hv => h'.2 (_root_.Units.ext hv))) h₂
  let w : InfinitePlace K := Classical.arbitrary _
  let g := w.embedding.comp (algebraMap (𝓞 K) K)
  have hvol (x : 𝓞 K) : mass (principal x) = ‖g x‖ * ‖g x‖ := by
    rw [principal_mass, quadratic_vol w, ← w.norm_embedding_eq, sq]
    rfl
  rw [hvol, map_sub] at h₁
  rw [hvol, map_add] at h₃
  have he := parallelogram_law_with_norm ℂ (g u.val) (g v.val)
  rw [← hvol, ← hvol, unit_mass, unit_mass] at he
  linarith

theorem imaginary_unit_order (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K] :
    Nat.card (𝓞 K)ˣ = 2 ∨ Nat.card (𝓞 K)ˣ = 4 ∨ Nat.card (𝓞 K)ˣ = 6 := by
  letI := imaginary_units_finite K
  letI : Fintype (𝓞 K)ˣ := Fintype.ofFinite _
  have hpos : 0 < Nat.card (𝓞 K)ˣ := Nat.card_pos
  have heven : 2 ∣ Nat.card (𝓞 K)ˣ := by
    have he : orderOf (-1 : (𝓞 K)ˣ) = 2 := by
      apply orderOf_eq_prime_iff.mpr
      exact ⟨by simp, fun h => (by norm_num : (-1 : 𝓞 K) ≠ 1)
        (congrArg _root_.Units.val h)⟩
    rw [← he]
    exact orderOf_dvd_natCard _
  have hr : Nat.card (Residue (2 : 𝓞 K)) = 4 := by
    have hm := mass_two K
    rw [mass, Ideal.absNorm_apply, Submodule.cardQuot_apply] at hm
    exact_mod_cast hm
  letI : Finite (Residue (2 : 𝓞 K)) := Nat.finite_of_card_ne_zero (by omega)
  letI : Fintype (Residue (2 : 𝓞 K)) := Fintype.ofFinite _
  let f : (𝓞 K)ˣ → Residue (2 : 𝓞 K) := fun u => Ideal.Quotient.mk _ u.val
  let t := (Finset.univ : Finset (Residue (2 : 𝓞 K))).erase 0
  have ht : t.card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hr]
  have hf : Set.MapsTo f ↑(Finset.univ : Finset (𝓞 K)ˣ) ↑t := by
    intro u _
    apply Finset.mem_erase.mpr
    refine ⟨fun h => ?_, Finset.mem_univ _⟩
    have h₂ := mass_two_le u.ne_zero (mem_principal.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
    rw [unit_mass] at h₂
    norm_num at h₂
  have hb (r : Residue (2 : 𝓞 K)) : (Finset.univ.filter fun u => f u = r).card ≤ 2 := by
    rcases (Finset.univ.filter fun u => f u = r).eq_empty_or_nonempty with h|⟨u,hu⟩
    · rw [h,Finset.card_empty]; omega
    apply le_trans _ (Finset.card_le_two (a := u) (b := -u))
    apply Finset.card_le_card
    intro v hv
    have hv' : f v = f u := (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hu).2.symm
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact unit_same_mod_two _ _ (mem_principal.mp (Ideal.Quotient.eq.mp hv'))
  have hmax : Nat.card (𝓞 K)ˣ ≤ 6 := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hf]
    exact (Finset.sum_le_card_nsmul _ _ 2 (fun r _ => hb r)).trans (by rw [ht]; decide)
  omega

end IdealSieve
