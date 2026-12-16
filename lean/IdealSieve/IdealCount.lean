import IdealSieve.Discs
import IdealSieve.Baseline
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Linear counts, including the principal ideal class -/

open Filter InfinitePlace

theorem ideals_count_eq (K : Type*) [Field K] [NumberField K] (X : ℝ) :
    Nat.card {I : nonZeroDivisors (Ideal (𝓞 K)) // mass I.val ≤ X} = (ideals K X).card := by
  let s := {I : nonZeroDivisors (Ideal (𝓞 K)) | mass I.val ≤ X}
  have h : Set.BijOn Subtype.val s (ideals K X : Set (Ideal (𝓞 K))) := by
    refine ⟨fun I hI => mem_ideals.mpr
      ⟨mem_nonZeroDivisors_iff_ne_zero.mp I.property,hI⟩, Subtype.val_injective.injOn, ?_⟩
    intro I hI
    obtain ⟨hi,hx⟩ := mem_ideals.mp hI
    exact ⟨⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩,hx,rfl⟩
  exact (Nat.card_congr (Set.BijOn.equiv _ h)).trans
    ((Nat.card_coe_set_eq _).trans (Set.ncard_coe_finset _))

theorem principal_count_eq (K : Type*) [Field K] [NumberField K] (X : ℝ) :
    Nat.card {I : nonZeroDivisors (Ideal (𝓞 K)) //
      mass I.val ≤ X ∧ ClassGroup.mk0 I = 1} = (principalRoots K X).card := by
  let s := {I : nonZeroDivisors (Ideal (𝓞 K)) | mass I.val ≤ X ∧ ClassGroup.mk0 I = 1}
  have h : Set.BijOn Subtype.val s (principalRoots K X : Set (Ideal (𝓞 K))) := by
    refine ⟨?_, Subtype.val_injective.injOn, ?_⟩
    · rintro ⟨I,hi⟩ ⟨hx,he⟩
      obtain ⟨q,hq⟩ := (Submodule.isPrincipal_iff I).mp ((ClassGroup.mk0_eq_one_iff hi).mp he)
      exact mem_principalRoots.mpr ⟨mem_ideals.mpr
        ⟨mem_nonZeroDivisors_iff_ne_zero.mp hi,hx⟩,q,hq.symm⟩
    · intro I hI
      obtain ⟨h₁,q,hq⟩ := mem_principalRoots.mp hI
      obtain ⟨hi,hx⟩ := mem_ideals.mp h₁
      refine ⟨⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩,⟨hx,?_⟩,rfl⟩
      exact (ClassGroup.mk0_eq_one_iff _).mpr ((Submodule.isPrincipal_iff I).mpr ⟨q,hq.symm⟩)
  exact (Nat.card_congr (Set.BijOn.equiv _ h)).trans
    ((Nat.card_coe_set_eq _).trans (Set.ncard_coe_finset _))

theorem one_principal {X : ℝ} (hx : 1 ≤ X) : (1 : Ideal (𝓞 K)) ∈ principalRoots K X := by
  exact mem_principalRoots.mpr ⟨mem_ideals.mpr ⟨one_ne_zero,by simpa [mass] using hx⟩,
    1, by simp [principal]⟩

theorem ideals_upper (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ((ideals K X).card : ℝ) ≤ C * X := by
  let A : ℝ := (2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
    Units.regulator K * classNumber K) / (Units.torsionOrder K * Real.sqrt |(discr K : ℝ)|)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).eventually_lt_const
    (show A < A + 1 by linarith))
  let D := ((ideals K Y).card : ℝ) + 1
  refine ⟨max D (A + 1), lt_max_of_lt_left (by unfold D; positivity), ?_⟩
  intro X hx
  by_cases h : Y ≤ X
  · have hu := (div_lt_iff₀ (zero_lt_one.trans_le hx)).mp (hY X h)
    rw [← ideals_count_eq]
    exact hu.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hx))
  · have hs : ideals K X ⊆ ideals K Y := by
      intro I hI
      obtain ⟨hi,hh⟩ := mem_ideals.mp hI
      exact mem_ideals.mpr ⟨hi,hh.trans (le_of_not_ge h)⟩
    have hu : ((ideals K X).card : ℝ) ≤ D :=
      (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (le_add_of_nonneg_right zero_le_one)
    exact (hu.trans (le_max_left _ _)).trans
      (le_mul_of_one_le_right (le_max_of_le_left (by unfold D; positivity)) hx)

theorem principal_lower (K : Type*) [Field K] [NumberField K] :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 1 ≤ X → c * X ≤ ((principalRoots K X).card : ℝ) := by
  let A : ℝ := (2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * Units.regulator K) /
    (Units.torsionOrder K * Real.sqrt |(discr K : ℝ)|)
  have ha : 0 < A := by
    have h₁ := Units.regulator_pos K
    have h₂ := Units.torsionOrder_pos K
    have h₃ : (discr K : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
    unfold A
    positivity
  have ht := NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop K 1
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (ht.eventually_const_lt (show A / 2 < A by linarith))
  let T := max Y 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨min (A / 2) (1 / T), by positivity, ?_⟩
  intro X hx
  by_cases h : Y ≤ X
  · have hl := (lt_div_iff₀ (zero_lt_one.trans_le hx)).mp (hY X h)
    rw [← principal_count_eq]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (zero_le_one.trans hx)).trans hl.le
  · have hl : (1 : ℝ) ≤ (principalRoots K X).card := by
      exact_mod_cast (show 1 ≤ (principalRoots K X).card from
        Finset.card_pos.mpr ⟨1,one_principal hx⟩)
    calc
      _ ≤ 1 / T * T := mul_le_mul (min_le_right _ _) ((le_of_not_ge h).trans
        (le_max_left _ _)) (zero_le_one.trans hx) (by positivity)
      _ = 1 := div_mul_cancel₀ _ hT.ne'
      _ ≤ _ := hl

end IdealSieve
