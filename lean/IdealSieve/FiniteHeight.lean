import IdealSieve.LocalValues
import IdealSieve.Residue
import Mathlib.NumberTheory.NumberField.ProductFormula

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## The finite part of the multiplicative height -/

open IsDedekindDomain

theorem numerator_cross {x : K} {a b : 𝓞 K} (he : x * b = (a : K)) :
    principal b * num x = principal a * den x := by
  apply (FractionalIdeal.coeIdeal_inj (K := K)).mp
  have h (r : 𝓞 K) : (principal r : Fr K) = line (r : K) :=
    FractionalIdeal.coeIdeal_span_singleton _
  rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul, h, h, num_spec,
    ← mul_assoc, line_mul, mul_comm _ x, he]

theorem primary_mul (v : HeightOneSpectrum (𝓞 K)) {I J : Ideal (𝓞 K)} (hi : I ≠ 0)
    (hj : J ≠ 0) : v.maxPowDividing (I * J) = v.maxPowDividing I * v.maxPowDividing J := by
  rw [HeightOneSpectrum.maxPowDividing, ← Associates.mk_mul_mk,
    Associates.count_mul (Associates.mk_ne_zero.mpr hi) (Associates.mk_ne_zero.mpr hj)
      (Associates.irreducible_mk.mpr v.irreducible), pow_add]
  rfl

theorem primary_one (v : HeightOneSpectrum (𝓞 K)) {I : Ideal (𝓞 K)} (hi : I ≠ 0)
    (h : ¬ v.asIdeal ∣ I) : v.maxPowDividing I = 1 := by
  rw [HeightOneSpectrum.maxPowDividing, not_ne_iff.mp
    (mt (Associates.count_ne_zero_iff_dvd hi v.irreducible).mp h), pow_zero]

theorem primary_ge_one (v : HeightOneSpectrum (𝓞 K)) (I : Ideal (𝓞 K)) :
    1 ≤ mass (v.maxPowDividing I) :=
  one_le_mass (pow_ne_zero _ v.ne_bot)

theorem finite_place_unit (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    FinitePlace.equivHeightOneSpectrum.symm v x = 1 ↔ v.valuation K x = 1 := by
  rw [v.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_def', NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ _
    (RingOfIntegers.HeightOneSpectrum.one_lt_absNorm_nnreal v).ne'

theorem finite_ratio (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    FinitePlace.equivHeightOneSpectrum.symm v x * mass (v.maxPowDividing (num x)) =
      mass (v.maxPowDividing (den x)) := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb' := nonZeroDivisors.ne_zero hb
  have ha' : a ≠ 0 := by
    intro h
    rw [h, map_zero, zero_div] at he
    exact hx he.symm
  have hb₀ : (b : K) ≠ 0 := coe_nonzero hb'
  have hxb : x * b = (a : K) := (eq_div_iff hb₀).mp he.symm
  have he' := congrArg v.maxPowDividing (numerator_cross hxb)
  rw [primary_mul v (principal_ne_zero hb') (num_ne_zero hx),
    primary_mul v (principal_ne_zero ha') (den_ne_zero x)] at he'
  have he'' := congrArg mass he'
  rw [mass_mul, mass_mul] at he''
  let w := FinitePlace.equivHeightOneSpectrum.symm v
  have hi (r : 𝓞 K) (hr : r ≠ 0) :
      w (r : K) * mass (v.maxPowDividing (principal r)) = 1 := v.embedding_mul_absNorm hr
  have hm : w x * w (b : K) = w (a : K) := by
    change w.val x * w.val (b : K) = w.val (a : K)
    rw [← map_mul, hxb]
  change w x * _ = _
  calc
    _ = w x * w (b : K) * (mass (v.maxPowDividing (principal b)) *
        mass (v.maxPowDividing (num x))) := by
      rw [mul_assoc, ← mul_assoc (w (b : K)), hi b hb', one_mul]
    _ = _ := by rw [hm, he'', ← mul_assoc, hi a ha', one_mul]

theorem finite_height_factor (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    max 1 (FinitePlace.equivHeightOneSpectrum.symm v x) = mass (v.maxPowDividing (den x)) := by
  have he := finite_ratio v hx
  by_cases hd : v.asIdeal ∣ den x
  · have h := no_common_prime x (Ideal.prime_of_isPrime v.ne_bot v.isPrime) hd
    rw [primary_one v (num_ne_zero hx) h, mass_one, mul_one] at he
    rw [he, max_eq_right (primary_ge_one _ _)]
  · rw [primary_one v (den_ne_zero x) hd, mass_one] at he ⊢
    have hp := (FinitePlace.pos_iff (w := FinitePlace.equivHeightOneSpectrum.symm v)).mpr hx
    exact max_eq_left ((le_mul_of_one_le_right hp.le (primary_ge_one _ _)).trans he.le)

theorem den_product {x : K} (hx : x ≠ 0) :
    (∏ᶠ w : FinitePlace K, max 1 (w x)) = mass (den x) := by
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp_rw [finite_height_factor _ hx]
  let f := (Nat.castRingHom ℝ).toMonoidHom.comp
    (Ideal.absNorm (S := 𝓞 K)).toMonoidHom
  have hf : ∀ I : Ideal (𝓞 K), f I = 1 → I = 1 := by
    intro I h
    change (I.absNorm : ℝ) = 1 at h
    exact (Ideal.absNorm_eq_one_iff.mp (by exact_mod_cast h)).trans Ideal.one_eq_top.symm
  have he := f.map_finprod_of_preimage_one hf
    (fun v : HeightOneSpectrum (𝓞 K) => v.maxPowDividing (den x))
  rw [Ideal.finprod_heightOneSpectrum_factorization (den_ne_zero x)] at he
  exact he.symm

theorem height_by_places (x : K) :
    height x = (∏ᶠ w : FinitePlace K, max 1 (w x)) *
      ∏ v : InfinitePlace K, max 1 ‖v.embedding x‖ ^ v.mult := by
  simp only [height, InfinitePlace.norm_embedding_eq]
  by_cases hx : x = 0
  · subst x
    have hd : den (0 : K) = 1 := by
      rw [Ideal.one_eq_top, Ideal.eq_top_iff_one, mem_den]
      exact ⟨0,by simp⟩
    rw [hd, mass_one]
    have h (w : FinitePlace K) : w 0 = 0 := w.val.map_zero
    simp only [h, max_eq_left zero_le_one, finprod_one]
  · rw [den_product hx]

end IdealSieve
