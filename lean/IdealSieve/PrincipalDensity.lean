import IdealSieve.DivisorMean

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Many large principal ideals with small reciprocal divisor sum -/

theorem short_count {C : ℝ} (hc : 0 < C)
    (hu : ∀ X : ℝ, 1 ≤ X → ((ideals K X).card : ℝ) ≤ C * X)
    {X : ℝ} (hx : 0 ≤ X) : ((ideals K X).card : ℝ) ≤ C * X := by
  by_cases h : 1 ≤ X
  · exact hu X h
  have he : ideals K X = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro I hi
    obtain ⟨hI,hm⟩ := mem_ideals.mp hi
    exact h ((one_le_mass hI).trans hm)
  rw [he, Finset.card_empty, Nat.cast_zero]
  exact mul_nonneg hc.le hx

theorem many_principal (K : Type*) [Field K] [NumberField K] :
    ∃ a b T : ℝ, 0 < a ∧ 0 < b ∧ 0 < T ∧ ∀ X : ℝ, 1 ≤ X →
      ∃ s : Finset (Ideal (𝓞 K)), s ⊆ principalRoots K X ∧ b * X ≤ s.card ∧
        ∀ I ∈ s, a * X ≤ mass I ∧ loadSum I ≤ T := by
  obtain ⟨C,hc,hC⟩ := ideals_upper K
  obtain ⟨A,ha,hA⟩ := loadSum_mean K
  obtain ⟨d,hd,hd'⟩ := principal_lower K
  let a := d / (4 * C)
  let T := 4 * A / d
  have hap : 0 < a := by unfold a; positivity
  have htp : 0 < T := by unfold T; positivity
  refine ⟨a, d / 2, T, hap, by positivity, htp, fun X hx => ?_⟩
  have hx' := zero_lt_one.trans_le hx
  let L := ideals K (a * X)
  let H := (ideals K X).filter fun I => T < loadSum I
  have hl : (L.card : ℝ) ≤ d / 4 * X := by
    apply (short_count hc hC (mul_pos hap hx').le).trans
    unfold a
    exact le_of_eq (by field_simp)
  have hh : (H.card : ℝ) ≤ d / 4 * X := by
    have hs : H ⊆ ideals K X := Finset.filter_subset _ _
    have he := H.card_nsmul_le_sum loadSum T (fun I h => (Finset.mem_filter.mp h).2.le)
    rw [nsmul_eq_mul] at he
    apply le_of_mul_le_mul_right _ htp
    apply (he.trans (Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun I _ _ => loadSum_nonneg I))).trans
    apply (hA X hx).trans
    unfold T
    exact le_of_eq (by field_simp)
  let s := principalRoots K X \ (L ∪ H)
  refine ⟨s, Finset.sdiff_subset, ?_, ?_⟩
  · have h₀ : (principalRoots K X).card ≤ s.card + (L.card + H.card) :=
      Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (Finset.card_union_le L H) _)
    have h₁ := (hd' X hx).trans (Nat.cast_le.mpr h₀)
    rw [Nat.cast_add, Nat.cast_add] at h₁
    linarith
  · intro I hi
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    have hm := (mem_principalRoots.mp hi).1
    constructor
    · by_contra! h
      exact hn (Finset.mem_union_left _ (mem_ideals.mpr ⟨(mem_ideals.mp hm).1,h.le⟩))
    · by_contra! h
      exact hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,h⟩))

end IdealSieve
