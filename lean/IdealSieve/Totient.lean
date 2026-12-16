import IdealSieve.Annihilator
import IdealSieve.Baseline

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## The primitive character count via exclusion of prime divisors -/

open UniqueFactorizationMonoid

theorem prime_factor {I p : Ideal (𝓞 K)} (hi : I ≠ 0) :
    p ∈ primeFactors I ↔ Prime p ∧ p ∣ I :=
  mem_primeFactors.trans (mem_normalizedFactors_iff hi)

theorem distinct_prime {p q : Ideal (𝓞 K)} (hp : Prime p) (hq : Prime q)
    (h : q ≠ p) : ¬ q ∣ p :=
  fun hd => h (associated_iff_eq.mp ((hq.dvd_prime_iff_associated hp).mp hd))

/-- Exclude primes in the complementary ideal, with no restriction on their multiplicities in I. -/
def sift (I : Ideal (𝓞 K)) (s : Finset (Ideal (𝓞 K))) :=
  (killed I).filter fun α => ∃ J, I = conductor α * J ∧ ∀ p ∈ s, ¬ p ∣ J

theorem mem_sift {I : Ideal (𝓞 K)} (hi : I ≠ 0) {s : Finset (Ideal (𝓞 K))} {α : Freq K} :
    α ∈ sift I s ↔ ∃ J, I = conductor α * J ∧ ∀ p ∈ s, ¬ p ∣ J := by
  rw [sift, Finset.mem_filter, mem_killed hi]
  exact and_iff_right_of_imp fun ⟨J,hj,_⟩ => ⟨J,hj⟩

theorem sift_mul {I p : Ideal (𝓞 K)} (hi : I ≠ 0) (hp : Prime p)
    {s : Finset (Ideal (𝓞 K))} (hn : p ∉ s) (hs : ∀ q ∈ s, Prime q) :
    sift I s ⊆ sift (p * I) s := by
  intro α hα
  obtain ⟨J,hj,h⟩ := (mem_sift hi).mp hα
  refine (mem_sift (mul_ne_zero hp.ne_zero hi)).mpr
    ⟨p * J, by rw [hj, mul_left_comm], fun q hq hd => ?_⟩
  exact h q hq (((hs q hq).dvd_or_dvd hd).resolve_left
    (distinct_prime hp (hs q hq) (fun he => hn (he ▸ hq))))

theorem sift_insert {I p : Ideal (𝓞 K)} (hi : I ≠ 0) (hp : Prime p)
    (s : Finset (Ideal (𝓞 K))) : sift (p * I) (insert p s) = sift (p * I) s \ sift I s := by
  have hi' := mul_ne_zero hp.ne_zero hi
  ext α
  rw [Finset.mem_sdiff, mem_sift hi', mem_sift hi', mem_sift hi]
  constructor
  · rintro ⟨J,hj,h⟩
    refine ⟨⟨J,hj,fun q hq => h _ (Finset.mem_insert_of_mem hq)⟩, ?_⟩
    rintro ⟨A,ha,_⟩
    have he : J = p * A := by
      apply mul_left_cancel₀ (conductor_ne_zero α)
      rw [← hj, ha, mul_left_comm]
    exact h _ (Finset.mem_insert_self _ _) ⟨A,he⟩
  · rintro ⟨⟨J,hj,h⟩,h₀⟩
    refine ⟨J,hj,fun q hq hd => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl|h'
    · obtain ⟨A,rfl⟩ := hd
      rw [mul_left_comm (conductor α)] at hj
      exact h₀ ⟨A, mul_left_cancel₀ hp.ne_zero hj,
        fun t ht hd => h t ht (hd.trans (dvd_mul_left _ _))⟩
    · exact h q h' hd

theorem sift_all {I : Ideal (𝓞 K)} (hi : I ≠ 0) :
    sift I (primeFactors I) = primitive I := by
  ext α
  rw [mem_sift hi, mem_primitive]
  constructor
  · rintro ⟨J,hj,h⟩
    have hj' : J ≠ 0 := right_ne_zero_of_mul (hj ▸ hi : conductor α * J ≠ 0)
    have hu : IsUnit J := by
      by_contra hnu
      obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hj'
      exact h p ((prime_factor hi).mpr ⟨irreducible_iff_prime.mp hp,
        hj.symm ▸ hd.trans (dvd_mul_left J (conductor α))⟩) hd
    rw [Ideal.isUnit_iff, ← Ideal.one_eq_top] at hu
    rw [hu, mul_one] at hj
    exact hj.symm
  · intro h
    exact ⟨1,by rw [h, mul_one], fun p hp => ((prime_factor hi).mp hp).1.not_dvd_one⟩

theorem sift_card {I : Ideal (𝓞 K)} (hi : I ≠ 0) {s : Finset (Ideal (𝓞 K))}
    (hs : s ⊆ primeFactors I) :
    ((sift I s).card : ℝ) = mass I * ∏ p ∈ s, (1 - 1 / mass p) := by
  induction s using Finset.induction_on generalizing I with
  | empty =>
    have he : sift I ∅ = killed I := by
      ext α
      simp only [mem_sift hi, Finset.notMem_empty, false_implies, implies_true, and_true,
        mem_killed hi]
      rfl
    rw [he, killed_card hi, Finset.prod_empty, mul_one]
    rfl
  | @insert p s hn ih =>
    obtain ⟨hp,J,rfl⟩ := (prime_factor hi).mp (hs (Finset.mem_insert_self _ _))
    have hj := right_ne_zero_of_mul hi
    have hs' : s ⊆ primeFactors (p * J) := fun _ h => hs (Finset.mem_insert_of_mem h)
    have hpr (q) (hq : q ∈ s) := ((prime_factor hi).mp (hs' hq)).1
    have hsJ : s ⊆ primeFactors J := by
      intro q hq
      obtain ⟨h₁,h₂⟩ := (prime_factor hi).mp (hs' hq)
      exact (prime_factor hj).mpr ⟨h₁,(h₁.dvd_or_dvd h₂).resolve_left
        (distinct_prime hp h₁ (fun he => hn (he ▸ hq)))⟩
    have ha := Finset.card_sdiff_add_card_eq_card (sift_mul hj hp hn hpr)
    rw [← sift_insert hj hp] at ha
    have hb := congrArg (Nat.cast : ℕ → ℝ) ha
    rw [Nat.cast_add, ih hi hs', ih hj hsJ, mass_mul] at hb
    rw [eq_sub_of_add_eq hb, mass_mul, Finset.prod_insert hn]
    have hu := (mass_pos hp.ne_zero).ne'
    field_simp

/-- The Euler product contains each prime ideal just once. -/
theorem primitive_card {I : Ideal (𝓞 K)} (hi : I ≠ 0) :
    ((primitive I).card : ℝ) = mass I * ∏ p ∈ primeFactors I, (1 - 1 / mass p) :=
  (sift_all hi) ▸ sift_card hi (Finset.Subset.refl _)

theorem primitive_le {I : Ideal (𝓞 K)} (hi : I ≠ 0) :
    (primitive I).card ≤ I.absNorm := by
  rw [← killed_card hi]
  exact Finset.card_le_card fun _ h => (mem_killed hi).mpr (dvd_of_eq (mem_primitive.mp h))

theorem prime_mass {p : Ideal (𝓞 K)} (hp : Prime p) : 2 ≤ mass p := by
  have h₁ := mt Ideal.absNorm_eq_zero_iff.mp hp.ne_zero
  have h₂ := mt Ideal.absNorm_eq_one_iff.mp (mt Ideal.isUnit_iff.mpr hp.not_unit)
  unfold mass
  exact_mod_cast (show 2 ≤ p.absNorm by omega)

end IdealSieve
