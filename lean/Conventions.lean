import IdealSieve.Translation
import IdealSieve.Sharpness

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-!
## Statement checks in the standard conventions

Here Point K is the quotient by the trace dual of the unit ideal defined by
Mathlib. The sets use Ideal.absNorm, Ideal.radical and InfinitePlace.
The function wave is the ordinary complex exponential of $2\pi i$ times
Algebra.trace. Every sum in set notation is finite by the comparison
lemmas. All bounds quantify over every system of lifts.
-/

open Standard

theorem local_statement_iff (K : Type*) [Field K] [NumberField K] (ε : ℝ) :
    (∃ M : ℕ, ∀ {B R : ℝ}, 2 ≤ B → 1 ≤ R → ∀ θ : InfinitePlace K → ℂ,
      (near θ B R ε).Finite ∧ (near θ B R ε).ncard ≤ M) ↔
    (∃ M : ℕ, ∀ {B R : ℝ}, 2 ≤ B → 1 ≤ R → ∀ θ : Centre K,
      (hits θ B R (1 / radius K (B ^ (1 + ε) * R))).card ≤ M) := by
  constructor
  · rintro ⟨M,hM⟩
    refine ⟨M, fun {_ _} hb hr θ => ?_⟩
    have h := (hM hb hr θ).2
    rwa [near_eq θ hb hr, Set.ncard_coe_finset] at h
  · rintro ⟨M,hM⟩
    refine ⟨M,fun {B R} hb hr θ => ⟨near_finite θ B R ε,?_⟩⟩
    rw [near_eq θ hb hr, Set.ncard_coe_finset]
    exact hM hb hr θ

theorem global_statement_iff (K : Type*) [Field K] [NumberField K] (ε : ℝ) :
    (∃ C : ℝ, 0 < C ∧ ∀ {B R N : ℝ}, 2 ≤ B → 1 ≤ R → 1 ≤ N →
      ∀ (w : InfinitePlace K → ℂ) (c : 𝓞 K → ℂ) (ρ : Point K → K),
        (∀ α, Submodule.Quotient.mk (ρ α) = α) →
        sampled (spectrum K B R) (window w N) c ρ ≤
          C * (N + B ^ (1 + ε) * R) * squareSum (window w N) c) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ {B R N : ℝ}, 2 ≤ B → 1 ≤ R → 1 ≤ N →
      ∀ (w : Centre K) (c : 𝓞 K → ℂ),
        (∑ α ∈ family K B R, ‖transform (box w N) c α‖ ^ 2) ≤
          C * (N + B ^ (1 + ε) * R) * energy (box w N) c) := by
  constructor
  · rintro ⟨C,hc,ht⟩
    exact ⟨C,hc,fun {_ _ _} hb hr hn w c =>
      (comparison (spectrum_eq K _ _) (window_eq w _) c _).mp (ht hb hr hn w c)⟩
  · rintro ⟨C,hc,ht⟩
    exact ⟨C,hc,fun {_ _ _} hb hr hn w c =>
      (comparison (spectrum_eq K _ _) (window_eq w _) c _).mpr (ht hb hr hn w c)⟩

/-- Theorem 1, with both ball cardinality and sampling translated. -/
theorem standard_theorem_one (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε) :
    (∃ M : ℕ, ∀ {B R : ℝ}, 2 ≤ B → 1 ≤ R → ∀ θ : InfinitePlace K → ℂ,
      (near θ B R ε).Finite ∧ (near θ B R ε).ncard ≤ M) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ {B R N : ℝ}, 2 ≤ B → 1 ≤ R → 1 ≤ N →
      ∀ (w : InfinitePlace K → ℂ) (c : 𝓞 K → ℂ) (ρ : Point K → K),
        (∀ α, Submodule.Quotient.mk (ρ α) = α) →
        sampled (spectrum K B R) (window w N) c ρ ≤
          C * (N + B ^ (1 + ε) * R) * squareSum (window w N) c) :=
  ⟨(local_statement_iff K ε).mpr (critical_balls jr he),
    (global_statement_iff K ε).mpr (radical_sieve jr he)⟩

/-- Corollary 2(a), as an iterated sum over nonzero ideals and exact conductors. -/
theorem standard_power (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε)
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q N : ℝ}, 2 ≤ Q → 1 ≤ N →
      ∀ (w : InfinitePlace K → ℂ) (c : 𝓞 K → ℂ) (ρ : Point K → K),
        (∀ α, Submodule.Quotient.mk (ρ α) = α) →
        iterated h Q (window w N) c ρ ≤
          C * (N + Q ^ ((h : ℝ) + 1 + ε)) * squareSum (window w N) c := by
  obtain ⟨C,hc,ht⟩ := power_sieve jr he hh
  exact ⟨C,hc,fun {_ _} hq hn w c =>
    (power_comparison (window_eq w _) h _ c _).mpr (ht hq hn w c)⟩

/-- Corollary 2(b), testing prime powers by ideal containment. -/
theorem standard_full (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε)
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B N : ℝ}, 2 ≤ B → 1 ≤ N →
      ∀ (w : InfinitePlace K → ℂ) (c : 𝓞 K → ℂ) (ρ : Point K → K),
        (∀ α, Submodule.Quotient.mk (ρ α) = α) →
        sampled (thick K h B) (window w N) c ρ ≤
          C * (N + B ^ (1 + 1 / (h : ℝ) + ε)) * squareSum (window w N) c := by
  obtain ⟨C,hc,ht⟩ := full_sieve jr he hh
  exact ⟨C,hc,fun {_ _} hb hn w c =>
    (comparison (thick_eq K _ _) (window_eq w _) c _).mpr (ht hb hn w c)⟩

/-- Corollary 3. The field can be any totally complex quadratic extension. -/
theorem standard_elements [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K]
    (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε) {h : ℕ} (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : K, δ ^ 2 = (discr K : K) →
      ∀ {Q N : ℝ}, 2 ≤ Q → 1 ≤ N → ∀ c : 𝓞 K → ℂ,
      ∀ ρ : ∀ q : 𝓞 K, Residues q → 𝓞 K,
        (∀ q r, Ideal.Quotient.mk (Ideal.span ({q} : Set (𝓞 K))) (ρ q r) = r) →
        elements δ h Q N c ρ ≤
          C * (N + Q ^ ((h : ℝ) + 1 + ε)) * squareSum (normDisc K N) c := by
  obtain ⟨C,hc,ht⟩ := element_sieve jr he hh
  refine ⟨C,hc,fun δ hδ {Q N} hq hn c => ?_⟩
  exact (element_comparison hδ h (Q := Q) (N := N) (by linarith) (by linarith) c _).mpr
    (ht δ hδ hq hn c)

theorem standard_rectangle_radical (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B R : ℝ}, 2 ≤ B → 1 ≤ R →
      ∀ r : InfinitePlace K → ℝ, (∀ v, 0 < r v) → 1 ≤ ∏ v, (r v) ^ v.mult →
      ∀ (w : InfinitePlace K → ℂ) (c : 𝓞 K → ℂ) (ρ : Point K → K),
        (∀ α, Submodule.Quotient.mk (ρ α) = α) →
        sampled (spectrum K B R) (rectangle w r) c ρ ≤ C *
          ((∏ v, (r v) ^ v.mult) + B ^ (1 + ε) * R) * squareSum (rectangle w r) c := by
  obtain ⟨C,hc,ht⟩ := rectangle_radical jr he
  exact ⟨C,hc,fun {_ _} hb hr r hp hn w c =>
    (comparison (spectrum_eq K _ _) (rectangle_eq w r) c _).mpr (ht hb hr r hp hn w c)⟩

theorem standard_rectangle_power (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε)
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : ℝ}, 2 ≤ Q →
      ∀ r : InfinitePlace K → ℝ, (∀ v, 0 < r v) → 1 ≤ ∏ v, (r v) ^ v.mult →
      ∀ (w : InfinitePlace K → ℂ) (c : 𝓞 K → ℂ) (ρ : Point K → K),
        (∀ α, Submodule.Quotient.mk (ρ α) = α) →
        iterated h Q (rectangle w r) c ρ ≤ C *
          ((∏ v, (r v) ^ v.mult) + Q ^ ((h : ℝ) + 1 + ε)) * squareSum (rectangle w r) c := by
  obtain ⟨C,hc,ht⟩ := rectangle_power jr he hh
  exact ⟨C,hc,fun {_} hq r hp hn w c =>
    (power_comparison (rectangle_eq w r) h _ c _).mpr (ht hq r hp hn w c)⟩

theorem standard_rectangle_full (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε)
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ}, 2 ≤ B →
      ∀ r : InfinitePlace K → ℝ, (∀ v, 0 < r v) → 1 ≤ ∏ v, (r v) ^ v.mult →
      ∀ (w : InfinitePlace K → ℂ) (c : 𝓞 K → ℂ) (ρ : Point K → K),
        (∀ α, Submodule.Quotient.mk (ρ α) = α) →
        sampled (thick K h B) (rectangle w r) c ρ ≤ C *
          ((∏ v, (r v) ^ v.mult) + B ^ (1 + 1 / (h : ℝ) + ε)) * squareSum (rectangle w r) c := by
  obtain ⟨C,hc,ht⟩ := rectangle_full jr he hh
  exact ⟨C,hc,fun {_} hb r hp hn w c =>
    (comparison (thick_eq K _ _) (rectangle_eq w r) c _).mpr (ht hb r hp hn w c)⟩

end IdealSieve
