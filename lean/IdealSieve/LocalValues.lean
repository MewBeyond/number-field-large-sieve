import IdealSieve.Totient
import Mathlib.RingTheory.DedekindDomain.AdicValuation

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Denominators and height-one valuations in Mathlib -/

open UniqueFactorizationMonoid IsDedekindDomain

theorem ideal_radical {I : Ideal (𝓞 K)} (hi : I ≠ 0) : I.radical = radical I := by
  rw [Ideal.radical_eq_sInf]
  apply le_antisymm
  · rw [← Ideal.dvd_iff_le, radical]
    apply Finset.prod_dvd_of_isRelPrime
    · exact fun _ ha _ hb hne => pairwise_primeFactors_isRelPrime ha hb hne
    · intro p hp
      obtain ⟨h₁,h₂⟩ := (prime_factor hi).mp hp
      exact Ideal.dvd_iff_le.mpr (sInf_le ⟨Ideal.dvd_iff_le.mp h₂,Ideal.isPrime_of_prime h₁⟩)
  · apply le_sInf
    rintro p ⟨hp,hpr⟩
    have hd := Ideal.dvd_iff_le.mpr hp
    have h₀ := ne_zero_of_dvd_ne_zero hi hd
    exact Ideal.dvd_iff_le.mp ((dvd_radical_iff_of_irreducible
      (Ideal.prime_of_isPrime h₀ hpr).irreducible hi).mpr hd)

theorem no_common_prime (x : K) {p : Ideal (𝓞 K)} (hp : Prime p)
    (hd : p ∣ den x) : ¬ p ∣ num x := by
  rintro ⟨A,ha⟩
  obtain ⟨D,hd⟩ := hd
  have hp' : (p : Fr K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hp.ne_zero
  have he : line x * (D : Fr K) = (A : Fr K) := by
    have h := num_spec x
    rw [ha, hd, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul,
      mul_left_comm (line x)] at h
    exact mul_left_cancel₀ hp' h.symm
  have hD : D ≤ den x := by
    apply (FractionalIdeal.coeIdeal_le_coeIdeal K).mp
    apply (le_multipliers FractionalIdeal.coeIdeal_le_one).mpr
    rw [he]
    exact FractionalIdeal.coeIdeal_le_one
  have hn : D ≠ 0 := right_ne_zero_of_mul (hd ▸ den_ne_zero x : p * D ≠ 0)
  rw [hd, ← Ideal.dvd_iff_le] at hD
  exact hp.not_dvd_one ((mul_dvd_mul_iff_right hn).mp (by simpa using hD))

theorem den_at_place (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    v.valuation K x ≤ 1 ↔ ¬ v.asIdeal ∣ den x := by
  constructor
  · intro hx hd
    apply no_common_prime x (Ideal.prime_of_isPrime v.ne_bot v.isPrime) hd
    apply Ideal.dvd_iff_le.mpr
    intro a ha
    have ha' : (a : K) ∈ (num x : Fr K) := FractionalIdeal.mem_coeIdeal_of_mem _ ha
    rw [num_spec] at ha'
    obtain ⟨y,hy,he⟩ := FractionalIdeal.mem_singleton_mul.mp ha'
    obtain ⟨b,hb,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
    have h₁ := (v.valuation_lt_one_iff_mem (K := K) b).mpr (Ideal.dvd_iff_le.mp hd hb)
    rw [← v.valuation_lt_one_iff_mem (K := K)]
    change v.valuation K (a : K) < 1
    rw [he,map_mul]
    exact (mul_le_of_le_one_left (WithZero.zero_le _) hx).trans_lt h₁
  · intro h
    rw [Ideal.dvd_iff_le] at h
    obtain ⟨b,hb,hp⟩ := Set.not_subset.mp h
    have he : v.valuation K (b : K) = 1 := le_antisymm (v.valuation_le_one b)
      (le_of_not_gt (mt (v.valuation_lt_one_iff_mem b).mp hp))
    obtain ⟨a,ha⟩ := mem_den.mp hb
    have ht : v.valuation K (a : K) ≤ 1 := v.valuation_le_one _
    rwa [ha, map_mul, he, mul_one] at ht

theorem unit_at_place (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = 1 ↔ ¬ v.asIdeal ∣ num x ∧ ¬ v.asIdeal ∣ den x := by
  rw [num_eq_den_inv hx, ← den_at_place, ← den_at_place, map_inv₀,
    inv_le_one₀ ((v.valuation K).pos_iff.mpr hx), and_comm]
  exact le_antisymm_iff

theorem contact_at_place (v : HeightOneSpectrum (𝓞 K)) {x : K}
    (hx : x ≠ 0) (hx' : x ≠ 1) :
    ¬ v.asIdeal ∣ contact x ↔ v.valuation K x = 1 ∧ v.valuation K (1 - x) = 1 := by
  have hp := Ideal.prime_of_isPrime v.ne_bot v.isPrime
  rw [contact, hp.dvd_mul, hp.dvd_mul, unit_at_place v hx,
    unit_at_place v (sub_ne_zero.mpr (Ne.symm hx')), den_one_sub]
  tauto

end IdealSieve
