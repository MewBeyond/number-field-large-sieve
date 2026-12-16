import IdealSieve.Mesh

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## The critical large sieve -/

def sieveFactor (K : Type*) [Field K] [NumberField K] (M : ℕ) :=
  sampleFactor (deg K) * ((M : ℝ) + 1) * boxFactor K

theorem sieveFactor_pos (K : Type*) [Field K] [NumberField K] (M : ℕ) :
    0 < sieveFactor K M :=
  mul_pos (mul_pos (sampleFactor_pos _) (by positivity)) (boxFactor_pos _)

theorem sieve_of_density {M : ℕ} {X N : ℝ} (hx : 1 ≤ X) (hn : 1 ≤ N)
    (t : Finset (Freq K))
    (ht : ∀ {L : ℕ} (hl : 0 < L), radius K X ≤ L →
      ∀ b, (t.filter fun α => cell hl α = b).card ≤ M)
    (w : Centre K) (s : Finset (𝓞 K)) (hs : s ⊆ box w N) (c : 𝓞 K → ℂ) :
    (∑ α ∈ t, ‖transform s c α‖ ^ 2) ≤ sieveFactor K M * (N + X) * energy s c := by
  obtain ⟨L,hl,hwidth,hL,hvol⟩ := choose_mesh K hn hx
  obtain ⟨a,u,ha,he⟩ := shift_grid hl s (fun _ h _ h' i =>
    (box_width hn hs h h' i).trans_lt hwidth)
  have hb := sampled_energy hl s a c ha t point (cell hl)
    (fun α _ => residual_cell hl α) (ht hl hL)
  rw [card_index] at hb
  simp_rw [transform_shift s c _ a u he]
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _ _)
  unfold sieveFactor
  rw [mul_assoc _ (boxFactor K)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) (sampleFactor_pos _).le)
    hvol (by positivity) (mul_nonneg (sampleFactor_pos _).le (by positivity))

/-- The product budget form also applies to correlated conductor restrictions. -/
theorem budget_sieve (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B A X N : ℝ}, 1 ≤ B → 1 ≤ X → A * B ^ ε ≤ X → 1 ≤ N →
      ∀ (w : Centre K) (s : Finset (𝓞 K)), s ⊆ box w N →
      ∀ (t : Finset (Freq K)), (∀ α ∈ t, Budget B A (conductor α)) →
      ∀ c : 𝓞 K → ℂ, (∑ α ∈ t, ‖transform s c α‖ ^ 2) ≤ C * (N + X) * energy s c := by
  obtain ⟨M,hM⟩ := density jr he
  refine ⟨sieveFactor K M, sieveFactor_pos K M, ?_⟩
  intro B A X N hb hx ha hn w s hs t ht c
  exact sieve_of_density hx hn t (fun hl hL => hM hb hx ha hl hL t ht) w s hs c

theorem subfamily_sieve (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B R N : ℝ}, 1 ≤ B → 1 ≤ R → 1 ≤ N →
      ∀ (w : Centre K) (s : Finset (𝓞 K)), s ⊆ box w N →
      ∀ (t : Finset (Freq K)), (∀ α ∈ t, Allowed B R α) →
      ∀ c : 𝓞 K → ℂ, (∑ α ∈ t, ‖transform s c α‖ ^ 2) ≤
        C * (N + B ^ (1 + ε) * R) * energy s c := by
  obtain ⟨C,hc,h⟩ := budget_sieve jr he
  refine ⟨C,hc,?_⟩
  intro B R N hb hr hn w s hs t ht c
  exact h hb (scale_ge_one hb hr he) (scale_eq (zero_lt_one.trans_le hb)).le hn w s hs t
    (fun α hα => Budget.rectangle (ht _ hα).1 (ht _ hα).2) c

/-- Theorem 1(ii), summed over the full family. -/
theorem radical_sieve (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B R N : ℝ}, 2 ≤ B → 1 ≤ R → 1 ≤ N →
      ∀ (w : Centre K) (c : 𝓞 K → ℂ),
        (∑ α ∈ family K B R, ‖transform (box w N) c α‖ ^ 2) ≤
          C * (N + B ^ (1 + ε) * R) * energy (box w N) c := by
  obtain ⟨C,hc,h⟩ := subfamily_sieve jr he
  refine ⟨C,hc,?_⟩
  intro B R N hb hr hn w c
  exact h (by linarith) hr hn w _ (Finset.Subset.refl _) _
    (fun _ hα => mem_family.mp hα) c

end IdealSieve
