import IdealSieve.ResidueBijection
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Norm discs in an imaginary quadratic field -/

def principalRoots (K : Type*) [Field K] [NumberField K] (Q : ℝ) :=
  (ideals K Q).filter fun I => ∃ q : 𝓞 K, principal q = I

@[simp] theorem mem_principalRoots {Q : ℝ} {I : Ideal (𝓞 K)} :
    I ∈ principalRoots K Q ↔ I ∈ ideals K Q ∧ ∃ q : 𝓞 K, principal q = I :=
  Finset.mem_filter

def disc (K : Type*) [Field K] [NumberField K] (N : ℝ) := box (K := K) 0 N

def generators (K : Type*) [Field K] [NumberField K] (Q : ℝ) := (disc K Q).erase 0

variable [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K]

theorem unique_place (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K] :
    Subsingleton (InfinitePlace K) := by
  rw [← Fintype.card_le_one_iff_subsingleton,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero]
  have h := IsTotallyComplex.finrank K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two] at h
  omega

theorem quadratic_vol (v : InfinitePlace K) (x : K) : vol x = v x ^ 2 := by
  rw [vol_prod, Finset.prod_eq_single_of_mem v (Finset.mem_univ _), IsTotallyComplex.mult_eq]
  exact fun u _ h => (h ((unique_place K).elim u v)).elim

theorem mem_disc {N : ℝ} (hn : 0 ≤ N) {n : 𝓞 K} :
    n ∈ disc K N ↔ vol (n : K) ≤ N := by
  rw [disc, mem_box, Inside]
  have he : radius K N ^ 2 = N := by
    have hd : deg K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two _ _
    simpa only [hd] using radius_pow K hn
  have hr : 0 ≤ radius K N := Real.rpow_nonneg hn _
  simp only [Pi.zero_apply, sub_zero, InfinitePlace.norm_embedding_eq]
  have hp (v : InfinitePlace K) : v (n : K) ≤ radius K N ↔ vol (n : K) ≤ N := by
    rw [quadratic_vol v, ← pow_le_pow_iff_left₀ (place_nonneg v (n : K)) hr
      (by decide : 2 ≠ 0), he]
  constructor
  · intro h
    let v : InfinitePlace K := Classical.arbitrary _
    exact (hp v).mp (h v)
  · exact fun h v => (hp v).mpr h

theorem mem_generators {Q : ℝ} (hq : 0 ≤ Q) {q : 𝓞 K} :
    q ∈ generators K Q ↔ q ≠ 0 ∧ vol (q : K) ≤ Q := by
  rw [generators, Finset.mem_erase, mem_disc hq]

theorem generator_root {Q : ℝ} (hq : 0 ≤ Q) {q : 𝓞 K} (h : q ∈ generators K Q) :
    principal q ∈ principalRoots K Q := by
  obtain ⟨h₀,h₁⟩ := (mem_generators hq).mp h
  exact mem_principalRoots.mpr ⟨mem_ideals.mpr
    ⟨principal_ne_zero h₀, (principal_mass _).le.trans h₁⟩, q, rfl⟩

theorem imaginary_units_finite (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K] :
    Finite (𝓞 K)ˣ := by
  have hi (u : (𝓞 K)ˣ) : (u : 𝓞 K) ∈ disc K 1 := by
    rw [mem_disc zero_le_one, ← principal_mass, principal,
      Ideal.span_singleton_eq_top.mpr u.isUnit, ← Ideal.one_eq_top, mass_one]
  exact Finite.of_injective (fun u => (⟨u.val,hi u⟩ : ↥(disc K 1)))
    (fun _ _ he => Units.ext (congrArg Subtype.val he))

theorem generator_card {Q : ℝ} (hq : 0 ≤ Q) {I : Ideal (𝓞 K)} (hi : I ∈ principalRoots K Q) :
    ((generators K Q).filter fun q => principal q = I).card = Nat.card (𝓞 K)ˣ := by
  letI : Finite (𝓞 K)ˣ := imaginary_units_finite K
  letI := Fintype.ofFinite (𝓞 K)ˣ
  obtain ⟨hI,c,rfl⟩ := mem_principalRoots.mp hi
  obtain ⟨h0,hB⟩ := mem_ideals.mp hI
  have hc : c ≠ 0 := fun h => h0 (Ideal.span_singleton_eq_bot.mpr h)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun (u : (𝓞 K)ˣ) _ => c * (u : 𝓞 K))
  · intro u _
    have he : principal (c * u.val) = principal c :=
      (Ideal.span_singleton_eq_span_singleton.mpr ⟨u,rfl⟩).symm
    exact Finset.mem_filter.mpr ⟨(mem_generators hq).mpr
      ⟨mul_ne_zero hc u.ne_zero, by rw [← principal_mass, he]; exact hB⟩, he⟩
  · exact fun _ _ _ _ h => Units.ext (mul_left_cancel₀ hc h)
  · intro q h
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (Finset.mem_filter.mp h).2.symm
    exact ⟨u,Finset.mem_univ _,hu⟩

theorem sum_generators {Q : ℝ} (hq : 0 ≤ Q) (f : Ideal (𝓞 K) → ℝ) :
    (∑ q ∈ generators K Q, f (principal q)) =
      Nat.card (𝓞 K)ˣ * ∑ I ∈ principalRoots K Q, f I := by
  rw [← Finset.sum_fiberwise_of_maps_to'
    (fun _ h => generator_root hq h) f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [Finset.sum_const, nsmul_eq_mul, generator_card hq hI]

end IdealSieve
