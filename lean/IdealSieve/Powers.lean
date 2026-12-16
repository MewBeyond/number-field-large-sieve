import IdealSieve.Sieve

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Power conductors and full ideals -/

open UniqueFactorizationMonoid

/-- Only nonzero integral ideals are used as moduli. -/
def ideals (K : Type*) [Field K] [NumberField K] (Q : ℝ) : Finset (Ideal (𝓞 K)) :=
  (Ideal.finite_setOf_absNorm_le (S := 𝓞 K) ⌈Q⌉₊).toFinset.filter
    fun I => I ≠ 0 ∧ mass I ≤ Q

@[simp] theorem mem_ideals {I : Ideal (𝓞 K)} {Q : ℝ} :
    I ∈ ideals K Q ↔ I ≠ 0 ∧ mass I ≤ Q := by
  rw [ideals, Finset.mem_filter, Set.Finite.mem_toFinset]
  refine and_iff_right_of_imp (fun h => ?_)
  exact Nat.cast_le (α := ℝ) |>.mp (h.2.trans (Nat.le_ceil Q))

def primitive (I : Ideal (𝓞 K)) :=
  (bounded_conductor_finite K (mass I)).toFinset.filter fun α => conductor α = I

@[simp] theorem mem_primitive {I : Ideal (𝓞 K)} {α : Freq K} :
    α ∈ primitive I ↔ conductor α = I := by
  rw [primitive, Finset.mem_filter, Set.Finite.mem_toFinset]
  exact and_iff_right_of_imp (fun h => show mass (conductor α) ≤ mass I by rw [h])

theorem ideal_pow_inj {h : ℕ} (hh : 0 < h) {I J : Ideal (𝓞 K)} (hi : I ≠ 0) (hj : J ≠ 0)
    (he : I ^ h = J ^ h) : I = J := by
  have he' : normalizedFactors I = normalizedFactors J := by
    have h₀ := congrArg normalizedFactors he
    rw [normalizedFactors_pow, normalizedFactors_pow] at h₀
    apply Multiset.ext.mpr
    intro a
    have hh' := congrArg (Multiset.count a) h₀
    rw [Multiset.count_nsmul, Multiset.count_nsmul] at hh'
    exact Nat.eq_of_mul_eq_mul_left hh hh'
  exact (prod_normalizedFactors_eq_self hi).symm.trans
    ((congrArg Multiset.prod he').trans (prod_normalizedFactors_eq_self hj))

def powers (K : Type*) [Field K] [NumberField K] (h : ℕ) (Q : ℝ) :=
  (ideals K Q).biUnion fun I => primitive (I ^ h)

@[simp] theorem mem_powers {h : ℕ} {Q : ℝ} {α : Freq K} :
    α ∈ powers K h Q ↔ ∃ I : Ideal (𝓞 K), (I ≠ 0 ∧ mass I ≤ Q) ∧ conductor α = I ^ h := by
  simp only [powers, Finset.mem_biUnion, mem_ideals, mem_primitive]

theorem power_sum {h : ℕ} (hh : 0 < h) (Q : ℝ) (f : Freq K → ℝ) :
    (∑ α ∈ powers K h Q, f α) = ∑ I ∈ ideals K Q, ∑ α ∈ primitive (I ^ h), f α := by
  apply Finset.sum_biUnion
  apply Finset.pairwiseDisjoint_iff.mpr
  rintro I hi J hj ⟨α,hα⟩
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hα
  exact ideal_pow_inj hh (mem_ideals.mp hi).1 (mem_ideals.mp hj).1
    ((mem_primitive.mp h₁).symm.trans (mem_primitive.mp h₂))

theorem power_allowed {h : ℕ} (hh : 0 < h) {Q : ℝ} {α : Freq K}
    (ha : α ∈ powers K h Q) : Allowed (Q ^ h) Q α := by
  obtain ⟨I,⟨hi,hb⟩,he⟩ := mem_powers.mp ha
  rw [Allowed, he, mass_pow, supportMass, radical_pow _ hh.ne']
  exact ⟨pow_le_pow_left₀ (mass_nonneg I) hb _, (supportMass_le hi).trans hb⟩

/-- Each nonzero prime ideal dividing the modulus occurs at least h times. -/
def Full (h : ℕ) (I : Ideal (𝓞 K)) : Prop :=
  ∀ p : Ideal (𝓞 K), p ≠ 0 → p.IsPrime → p ∣ I → p ^ h ∣ I

theorem full_iff {I : Ideal (𝓞 K)} (hi : I ≠ 0) {h : ℕ} :
    Full h I ↔ radical I ^ h ∣ I := by
  constructor
  · intro hf
    rw [radical, ← Finset.prod_pow]
    apply Finset.prod_dvd_of_isRelPrime
    · exact fun _ ha _ hb hne => (pairwise_primeFactors_isRelPrime ha hb hne).pow
    · intro p hp
      have hm := mem_primeFactors.mp hp
      have hpr := prime_of_normalized_factor p hm
      exact hf p hpr.ne_zero (Ideal.isPrime_of_prime hpr) (dvd_of_mem_normalizedFactors hm)
  · intro hr p hp hprime hd
    have hir := (Ideal.prime_of_isPrime hp hprime).irreducible
    exact (pow_dvd_pow_of_dvd ((dvd_radical_iff_of_irreducible hir hi).mpr hd) h).trans hr

def fullFamily (K : Type*) [Field K] [NumberField K] (h : ℕ) (B : ℝ) :=
  (bounded_conductor_finite K B).toFinset.filter fun α => Full h (conductor α)

@[simp] theorem mem_fullFamily {h : ℕ} {B : ℝ} {α : Freq K} :
    α ∈ fullFamily K h B ↔ mass (conductor α) ≤ B ∧ Full h (conductor α) := by
  rw [fullFamily, Finset.mem_filter, Set.Finite.mem_toFinset]
  rfl

theorem full_allowed {h : ℕ} (hh : 0 < h) {B : ℝ} {α : Freq K}
    (ha : α ∈ fullFamily K h B) : Allowed B (B ^ (h : ℝ)⁻¹) α := by
  obtain ⟨hb,hf⟩ := mem_fullFamily.mp ha
  have hi := conductor_ne_zero α
  have hp := mass_mono ((full_iff hi).mp hf) hi
  rw [mass_pow] at hp
  refine ⟨hb,?_⟩
  have hr := Real.rpow_le_rpow (pow_nonneg (mass_nonneg _) _) (hp.trans hb)
    (by positivity : 0 ≤ (h : ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (mass_nonneg _) hh.ne'] at hr

end IdealSieve
