import IdealSieve.StandardFamilies
import IdealSieve.Elements
import IdealSieve.UnitOrder

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve
namespace Standard

variable {K : Type*} [Field K] [NumberField K]

/-! ## Element moduli and arbitrary complete sets of representatives -/

abbrev Residues (q : 𝓞 K) := 𝓞 K ⧸ Ideal.span ({q} : Set (𝓞 K))

def normDisc (K : Type*) [Field K] [NumberField K] (N : ℝ) : Set (𝓞 K) :=
  {n | ((|Algebra.norm ℚ (n : K)| : ℚ) : ℝ) ≤ N}

def moduli (K : Type*) [Field K] [NumberField K] (Q : ℝ) : Set (𝓞 K) :=
  {q ∈ normDisc K Q | q ≠ 0}

def elements (δ : K) (h : ℕ) (Q N : ℝ) (c : 𝓞 K → ℂ)
    (ρ : ∀ q : 𝓞 K, Residues q → 𝓞 K) :=
  ∑ᶠ q ∈ moduli K Q, ∑ᶠ r ∈ {r : Residues (q ^ h) | IsUnit r},
    ‖integralSum (normDisc K N) c ((ρ (q ^ h) r : K) / (δ * (q : K) ^ h))‖ ^ 2

variable [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K]

theorem normDisc_eq (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K] {N : ℝ} (hn : 0 ≤ N) :
    normDisc K N = (disc K N : Set (𝓞 K)) := by
  ext n
  exact (mem_disc hn).symm

theorem moduli_eq (K : Type*) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K] {Q : ℝ} (hq : 0 ≤ Q) :
    moduli K Q = (generators K Q : Set (𝓞 K)) := by
  ext n
  exact and_comm.trans (mem_generators hq).symm

omit [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K] in
theorem residues_eq {q : 𝓞 K} (hq : q ≠ 0) :
    {r : Residues q | IsUnit r} = (reducedResidues q : Set (Residue q)) := by
  ext r
  exact (mem_reducedResidues hq r).symm

theorem elements_eq {δ : K} (hδ : δ ^ 2 = (discr K : K)) (h : ℕ)
    {Q N : ℝ} (hq : 0 ≤ Q) (hn : 0 ≤ N) (c : 𝓞 K → ℂ)
    (ρ : ∀ q : 𝓞 K, Residues q → 𝓞 K)
    (hρ : ∀ q r, Ideal.Quotient.mk (Ideal.span ({q} : Set (𝓞 K))) (ρ q r) = r) :
    elements δ h Q N c ρ = elementSum δ h Q N c := by
  rw [elements, moduli_eq K hq, normDisc_eq K hn, finsum_mem_coe_finset, elementSum]
  apply Finset.sum_congr rfl
  intro q hm
  have hq' := pow_ne_zero h ((mem_generators hq).mp hm).1
  rw [residues_eq hq']
  let g := fun r : Residue (q ^ h) =>
    ‖integralSum ↑(disc K N) c ((ρ (q ^ h) r : K) / (δ * (q : K) ^ h))‖ ^ 2
  apply (finsum_mem_coe_finset g (reducedResidues (q ^ h))).trans
  apply Finset.sum_congr rfl
  intro r _
  have he := residuePoint_mk hδ hq' (ρ (q ^ h) r)
  rw [show Ideal.Quotient.mk (principal (q ^ h)) (ρ (q ^ h) r) = r from hρ _ _] at he
  have hpow : ((q ^ h : 𝓞 K) : K) = (q : K) ^ h := map_pow (algebraMap (𝓞 K) K) q h
  rw [hpow] at he
  unfold g
  rw [elementTransform_eq, integralSum_eq (α := residuePoint δ r) he.symm]

omit [NumberField K] [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K] in
theorem unit_criterion {q a : 𝓞 K} {h : ℕ} (hh : 0 < h) {r : Residues (q ^ h)}
    (hr : Ideal.Quotient.mk (Ideal.span ({q ^ h} : Set (𝓞 K))) a = r) :
    IsUnit r ↔ Ideal.span ({a,q} : Set (𝓞 K)) = ⊤ := by
  have hu := unit_mk_iff (q := q ^ h) (r := a)
  rw [show Ideal.Quotient.mk (principal (q ^ h)) a = r from hr] at hu
  rw [Ideal.span_insert, ← Ideal.isCoprime_iff_sup_eq,
    Ideal.isCoprime_span_singleton_iff]
  exact hu.trans ⟨fun ha => ha.of_isCoprime_of_dvd_right (dvd_pow_self _ hh.ne'),
    fun ha => ha.pow_right⟩

theorem disc_by_embedding (v : InfinitePlace K) (N : ℝ) :
    normDisc K N = {x : 𝓞 K | ‖v.embedding (x : K)‖ ^ 2 ≤ N} := by
  ext x
  change vol (x : K) ≤ N ↔ ‖v.embedding (x : K)‖ ^ 2 ≤ N
  rw [quadratic_vol v, v.norm_embedding_eq]

end Standard

end IdealSieve
