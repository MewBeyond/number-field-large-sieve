import IdealSieve.StandardElements

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve
namespace Standard

variable {K : Type*} [Field K] [NumberField K]

/-! ## Pointwise equivalence of statements, including their right-hand sides -/

theorem comparison {S : Set (Point K)} {W : Set (𝓞 K)} {t : Finset (Freq K)}
    {s : Finset (𝓞 K)} (hS : S = (t : Set (Freq K))) (hW : W = ↑s)
    (c : 𝓞 K → ℂ) (D : ℝ) :
    (∀ ρ : Point K → K, (∀ α, Submodule.Quotient.mk (ρ α) = α) →
      sampled S W c ρ ≤ D * squareSum W c) ↔
    (∑ α ∈ t, ‖transform s c α‖ ^ 2) ≤ D * energy s c := by
  rw [hS, hW, squareSum_eq]
  constructor
  · intro h
    have he (α : Point K) : Submodule.Quotient.mk (lift α) = α := project_lift α
    rw [← sampled_eq (fun α => lift α) he]
    exact h _ he
  · intro h ρ hρ
    rw [sampled_eq ρ hρ]
    exact h

theorem power_comparison {W : Set (𝓞 K)} {s : Finset (𝓞 K)} (hW : W = ↑s)
    (h : ℕ) (Q : ℝ) (c : 𝓞 K → ℂ) (D : ℝ) :
    (∀ ρ : Point K → K, (∀ α, Submodule.Quotient.mk (ρ α) = α) →
      iterated h Q W c ρ ≤ D * squareSum W c) ↔
    (∑ I ∈ ideals K Q, ∑ α ∈ primitive (I ^ h), ‖transform s c α‖ ^ 2) ≤ D * energy s c := by
  rw [hW, squareSum_eq]
  constructor
  · intro ht
    have he (α : Point K) : Submodule.Quotient.mk (lift α) = α := project_lift α
    rw [← iterated_eq (fun α => lift α) he]
    exact ht _ he
  · intro ht ρ hρ
    rw [iterated_eq ρ hρ]
    exact ht

theorem element_comparison [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K]
    {δ : K} (hδ : δ ^ 2 = (discr K : K)) (h : ℕ) {Q N : ℝ} (hq : 0 ≤ Q) (hn : 0 ≤ N)
    (c : 𝓞 K → ℂ) (D : ℝ) :
    (∀ ρ : ∀ q : 𝓞 K, Residues q → 𝓞 K,
      (∀ q r, Ideal.Quotient.mk (Ideal.span ({q} : Set (𝓞 K))) (ρ q r) = r) →
      elements δ h Q N c ρ ≤ D * squareSum (normDisc K N) c) ↔
    elementSum δ h Q N c ≤ D * energy (disc K N) c := by
  rw [normDisc_eq K hn,squareSum_eq]
  constructor
  · intro ht
    let ρ := fun (q : 𝓞 K) (r : Residues q) => representative r
    have he : ∀ q r, Ideal.Quotient.mk (Ideal.span ({q} : Set (𝓞 K))) (ρ q r) = r :=
      fun _ r => mk_representative r
    rw [← elements_eq hδ h hq hn c ρ he]
    exact ht _ he
  · intro ht ρ hρ
    rw [elements_eq hδ h hq hn c ρ hρ]
    exact ht

end Standard

end IdealSieve
