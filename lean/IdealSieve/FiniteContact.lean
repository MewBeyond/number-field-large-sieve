import IdealSieve.FiniteHeight

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## A single finite-place charge across the whole tuple -/

open IsDedekindDomain UniqueFactorizationMonoid

def placeStep {m : ℕ} (z : Fin m → K) (w : FinitePlace K) : ℝ :=
  if ∀ i, w (z i) = 1 ∧ w (1 - z i) = 1 then 0
  else Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)

theorem contact_prod_ne_zero {m : ℕ} {z : Fin m → K} (h₀ : ∀ i, z i ≠ 0)
    (h₁ : ∀ i, z i ≠ 1) : ∏ i, contact (z i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (mul_ne_zero (num_ne_zero (h₀ i)) (den_ne_zero _))
      (num_ne_zero (sub_ne_zero.mpr (Ne.symm (h₁ i))))

theorem marked_places {m : ℕ} {z : Fin m → K} (h₀ : ∀ i, z i ≠ 0) (h₁ : ∀ i, z i ≠ 1)
    (v : HeightOneSpectrum (𝓞 K)) :
    (∀ i, FinitePlace.equivHeightOneSpectrum.symm v (z i) = 1 ∧
      FinitePlace.equivHeightOneSpectrum.symm v (1 - z i) = 1) ↔
    v.asIdeal ∉ primeFactors (∏ i, contact (z i)) := by
  have hp := Ideal.prime_of_isPrime v.ne_bot v.isPrime
  simp only [prime_factor (contact_prod_ne_zero h₀ h₁), hp, true_and,
    hp.dvd_finset_prod_iff, Finset.mem_univ, not_exists, finite_place_unit]
  exact forall_congr' fun i => (contact_at_place v (h₀ i) (h₁ i)).symm

theorem joint_by_places {m : ℕ} {z : Fin m → K} (h₀ : ∀ i, z i ≠ 0)
    (h₁ : ∀ i, z i ≠ 1) :
    Real.log (mass (joint z)) = ∑ᶠ w : FinitePlace K, placeStep z w := by
  let s := primeFactors (∏ i, contact (z i))
  let f := fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal
  have hinj : Function.Injective f := fun _ _ h => HeightOneSpectrum.ext h
  let t := s.preimage f hinj.injOn
  have hp (p) (h : p ∈ s) := ((prime_factor (contact_prod_ne_zero h₀ h₁)).mp h).1
  have he (v : HeightOneSpectrum (𝓞 K)) :
      placeStep z (FinitePlace.equivHeightOneSpectrum.symm v) =
        if v ∈ t then Real.log (mass (f v)) else 0 := by
    have hv : v ∈ t ↔ f v ∈ s := Finset.mem_preimage
    rw [placeStep]
    have hm : (FinitePlace.equivHeightOneSpectrum.symm v).maximalIdeal = v :=
      FinitePlace.equivHeightOneSpectrum.apply_symm_apply v
    rw [hm]
    by_cases h : v ∈ t
    · rw [if_pos h, if_neg (mt (marked_places h₀ h₁ v).mp (not_not.mpr (hv.mp h)))]
      rfl
    · rw [if_neg h, if_pos ((marked_places h₀ h₁ v).mpr (mt hv.mpr h))]
  have hsup : Function.support (fun v => placeStep z
      (FinitePlace.equivHeightOneSpectrum.symm v)) ⊆ (t : Set _) := by
    intro v hv
    by_contra h
    exact hv ((he v).trans (if_neg h))
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    finsum_eq_sum_of_support_subset _ hsup]
  change Real.log (mass (∏ p ∈ s, p)) = _
  rw [mass_prod, Real.log_prod _ _ (fun p h => (mass_pos (hp p h).ne_zero).ne')]
  have hpre := Finset.sum_preimage f s hinj.injOn (fun p => Real.log (mass p))
    (fun p h hn => (hn ⟨⟨p,Ideal.isPrime_of_prime (hp p h),(hp p h).ne_zero⟩,rfl⟩).elim)
  exact hpre.symm.trans (Finset.sum_congr rfl fun v h => ((he v).trans (if_pos h)).symm)

end IdealSieve
