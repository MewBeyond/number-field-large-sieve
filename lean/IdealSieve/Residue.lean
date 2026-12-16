import IdealSieve.Codifferent
import IdealSieve.Corollaries

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K]

/-! ## Reduced residues, including the unit modulus -/

def principal (q : 𝓞 K) := Ideal.span ({q} : Set (𝓞 K))

@[simp] theorem mem_principal {q b : 𝓞 K} : b ∈ principal q ↔ q ∣ b :=
  Ideal.mem_span_singleton

theorem principal_ne_zero {q : 𝓞 K} (hq : q ≠ 0) : principal q ≠ 0 :=
  mt Ideal.span_singleton_eq_bot.mp hq

theorem principal_pow (q : 𝓞 K) (h : ℕ) : principal (q ^ h) = principal q ^ h :=
  (Ideal.span_singleton_pow q h).symm

section

variable [NumberField K]

theorem coe_nonzero {q : 𝓞 K} (hq : q ≠ 0) : (q : K) ≠ 0 :=
  (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective _ _)).mpr hq

theorem principal_mass (q : 𝓞 K) : mass (principal q) = vol (q : K) := by
  have h : (principal q : Fr K) = line (q : K) * (↑(1 : Ideal (𝓞 K)) : Fr K) := by
    rw [principal, FractionalIdeal.coeIdeal_span_singleton, Ideal.one_eq_top,
      FractionalIdeal.coeIdeal_top, mul_one]
    rfl
  rw [mass_scaled h, mass_one, mul_one]

end

abbrev Residue (q : 𝓞 K) := 𝓞 K ⧸ principal q

def representative {I : Ideal (𝓞 K)} (r : 𝓞 K ⧸ I) : 𝓞 K :=
  (Ideal.Quotient.mk_surjective r).choose

@[simp] theorem mk_representative {I : Ideal (𝓞 K)} (r : 𝓞 K ⧸ I) :
    Ideal.Quotient.mk I (representative r) = r :=
  (Ideal.Quotient.mk_surjective r).choose_spec

theorem unit_mk_iff {q r : 𝓞 K} :
    IsUnit (Ideal.Quotient.mk (principal q) r) ↔ IsCoprime r q := by
  rw [isUnit_iff_exists_inv']
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (principal q)),
      Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_principal] at hb
    obtain ⟨u,hu⟩ := hb
    exact ⟨a,-u,by linear_combination hu⟩
  · rintro ⟨a,b,h⟩
    use Ideal.Quotient.mk (principal q) a
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (principal q)),
      Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_principal]
    exact ⟨-b, by linear_combination h⟩

variable [NumberField K]

theorem finite_residue {q : 𝓞 K} (hq : q ≠ 0) : Finite (Residue q) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (principal_ne_zero hq)

def reducedResidues (q : 𝓞 K) : Finset (Residue q) :=
  if hq : q ≠ 0 then
    letI : Finite (Residue q) := finite_residue hq
    letI := Fintype.ofFinite (Residue q)
    Finset.univ.filter IsUnit
  else ∅

theorem mem_reducedResidues {q : 𝓞 K} (hq : q ≠ 0) (r : Residue q) :
    r ∈ reducedResidues q ↔ IsUnit r := by
  simp [reducedResidues, hq]

theorem mem_reduced_power {q : 𝓞 K} (hq : q ≠ 0) {h : ℕ} (hh : 0 < h)
    (r : Residue (q ^ h)) :
    r ∈ reducedResidues (q ^ h) ↔ IsCoprime (representative r) q := by
  rw [mem_reducedResidues (pow_ne_zero _ hq)]
  have he := unit_mk_iff (q := q ^ h) (r := representative r)
  rw [mk_representative] at he
  rw [he]
  exact ⟨fun hu => hu.of_isCoprime_of_dvd_right (dvd_pow_self _ hh.ne'),
    fun hu => hu.pow_right⟩

end IdealSieve
