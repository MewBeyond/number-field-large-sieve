import IdealSieve.Shift

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## From cells of the trace torus to archimedean clusters -/

def cell {L : ℕ} (hl : 0 < L) (α : Freq K) : Grid (Index K) L :=
  fun i => locate hl (point α i) (point_mem α i)

theorem residual_cell {L : ℕ} (hl : 0 < L) (α : Freq K) (i : Index K) :
    |residual (cell hl α) (point α) i| ≤ 1 / (L : ℝ) := by
  have h := locate_bounds hl (point α i) (point_mem α i)
  exact (abs_of_nonneg h.1).le.trans h.2.le

theorem cell_close {L : ℕ} (hl : 0 < L) {α β : Freq K} (he : cell hl α = cell hl β)
    (i : Index K) : |point α i - point β i| ≤ 1 / (L : ℝ) := by
  have h : point α i - (cell hl α i).val / (L : ℝ) ∈ Set.Ico (0 : ℝ) (1 / L) :=
    locate_bounds hl _ (point_mem α i)
  rw [he] at h
  exact diff_in_cell h (locate_bounds hl _ (point_mem β i))

theorem density (jr : NumberFieldJointRadical K) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, ∀ {B A X : ℝ}, 1 ≤ B → 1 ≤ X → A * B ^ ε ≤ X →
      ∀ {L : ℕ} (hl : 0 < L), radius K X ≤ L →
      ∀ t : Finset (Freq K), (∀ α ∈ t, Budget B A (conductor α)) →
      ∀ b, (t.filter fun α => cell hl α = b).card ≤ M := by
  have hf := zero_lt_one.trans_le (frame_ge_one K)
  obtain ⟨M,hM⟩ := lift_bound jr hf he
  refine ⟨M, ?_⟩
  intro B A X hb hx ha L hl hL t hbudget b
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr hl
  have hr := radius_one_le K hx
  rw [← radius_pow K (zero_le_one.trans hx)] at ha
  apply hM hb hr ha _ reduced
    (fun α hα => hbudget α (Finset.mem_filter.mp hα).1)
    (fun α _ => project_reduced α) (fun α _ => arch_reduced α)
  intro α hα β hβ v
  have heq := (Finset.mem_filter.mp hα).2.trans (Finset.mem_filter.mp hβ).2.symm
  have hu := arch_point_difference (by positivity) (cell_close hl heq) v
  apply (mul_le_mul hu hL (zero_le_one.trans hr) (by positivity)).trans
  rw [mul_assoc, div_mul_cancel₀ _ hp.ne', mul_one]

def boxFactor (K : Type*) [Field K] [NumberField K] := (traceSize K * 2 + 2) ^ deg K

theorem boxFactor_pos (K : Type*) [Field K] [NumberField K] : 0 < boxFactor K := by
  have hp := zero_lt_one.trans_le (traceSize_ge_one K)
  unfold boxFactor
  positivity

theorem choose_mesh (K : Type*) [Field K] [NumberField K] {N X : ℝ} (hn : 1 ≤ N)
    (hx : 1 ≤ X) :
    ∃ L : ℕ, 0 < L ∧ traceSize K * (2 * radius K N) < L ∧ radius K X ≤ L ∧
      (L : ℝ) ^ deg K ≤ boxFactor K * (N + X) := by
  let t := max (radius K N) (radius K X)
  let a := traceSize K * (2 * radius K N) + radius K X
  have h₁ := radius_one_le K hn
  have h₂ := radius_one_le K hx
  have ht := zero_lt_one.trans_le (traceSize_ge_one K)
  have h₁' := zero_lt_one.trans_le h₁
  have h₂' := zero_lt_one.trans_le h₂
  have ha : 0 < a := by unfold a; positivity
  have hl : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨⌈a⌉₊, Nat.ceil_pos.mpr ha, (lt_add_of_pos_right _ h₂').trans_le hl,
    (le_add_of_nonneg_left (by positivity)).trans hl, ?_⟩
  have hu : (⌈a⌉₊ : ℝ) ≤ (traceSize K * 2 + 2) * t := by
    have hnt : radius K N ≤ t := le_max_left _ _
    have hxt : radius K X ≤ t := le_max_right _ _
    apply (Nat.ceil_lt_add_one ha.le).le.trans
    unfold a
    nlinarith [mul_le_mul_of_nonneg_left hnt ht.le]
  have hv : t ^ deg K ≤ N + X := by
    rcases le_total (radius K N) (radius K X) with h | h
    · simp only [t, max_eq_right h, radius_pow K (zero_le_one.trans hx)]
      exact le_add_of_nonneg_left (zero_le_one.trans hn)
    · simp only [t, max_eq_left h, radius_pow K (zero_le_one.trans hn)]
      exact le_add_of_nonneg_right (zero_le_one.trans hx)
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hu (deg K)).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hv (boxFactor_pos K).le

end IdealSieve
