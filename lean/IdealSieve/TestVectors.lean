import IdealSieve.VolumeLower
import IdealSieve.PowerCount

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Two explicit tests on the principal subfamily -/

def principalSum (h : ℕ) (Q N : ℝ) (c : 𝓞 K → ℂ) :=
  ∑ I ∈ principalRoots K Q, ∑ α ∈ primitive (I ^ h), ‖transform (disc K N) c α‖ ^ 2

theorem principalSum_nonneg (h : ℕ) (Q N : ℝ) (c : 𝓞 K → ℂ) :
    0 ≤ principalSum h Q N c :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

def spike (K : Type*) [Field K] (n : 𝓞 K) : ℂ := if n = 0 then 1 else 0

theorem spike_energy {N : ℝ} (hn : 1 ≤ N) : energy (disc K N) (spike K) = 1 := by
  rw [energy, Finset.sum_eq_single_of_mem 0 (zero_in_disc hn)]
  · simp [spike]
  · intro n _ h
    simp [spike,h]

theorem spike_transform {N : ℝ} (hn : 1 ≤ N) (α : Freq K) :
    transform (disc K N) (spike K) α = 1 := by
  rw [transform, Finset.sum_eq_single_of_mem 0 (zero_in_disc hn)]
  · simp [spike,character]
  · intro n _ h
    simp [spike,h]

theorem spike_sum {N : ℝ} (hn : 1 ≤ N) (Q : ℝ) (h : ℕ) :
    principalSum h Q N (spike K) =
      ∑ I ∈ principalRoots K Q, ((primitive (I ^ h)).card : ℝ) := by
  simp [principalSum,spike_transform hn]

theorem ones_energy (K : Type*) [Field K] [NumberField K] (N : ℝ) :
    energy (disc K N) (fun _ => 1) = (disc K N).card := by simp [energy]

theorem ones_sum (K : Type*) [Field K] [NumberField K] {Q : ℝ} (hq : 1 ≤ Q) (N : ℝ) (h : ℕ) :
    ((disc K N).card : ℝ) ^ 2 ≤ principalSum h Q N (fun _ : 𝓞 K => 1) := by
  have hz : (0 : Freq K) ∈ primitive ((1 : Ideal (𝓞 K)) ^ h) := by
    rw [mem_primitive, one_pow, conductor_eq_one_iff]
  unfold principalSum
  apply le_trans _ (Finset.single_le_sum (f := fun I =>
    ∑ α ∈ primitive (I ^ h), ‖transform (disc K N) (fun _ => 1) α‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (one_principal hq))
  apply le_trans _ (Finset.single_le_sum
    (f := fun α => ‖transform (disc K N) (fun _ => 1) α‖ ^ 2) (fun _ _ => sq_nonneg _) hz)
  simp [transform]

theorem principal_lower_test (K : Type*) [Field K] [NumberField K] {h : ℕ} (hh : 0 < h) :
    ∃ a : ℝ, 0 < a ∧ ∀ {Q N : ℝ}, 1 ≤ Q → 1 ≤ N →
      ∃ c : 𝓞 K → ℂ, 0 < energy (disc K N) c ∧
        a * (N + Q ^ (h + 1)) * energy (disc K N) c ≤ principalSum h Q N c := by
  obtain ⟨b,hb,hB⟩ := principal_power_count K hh
  obtain ⟨d,hd,hD⟩ := disc_lower K
  refine ⟨min b d / 2, by positivity, ?_⟩
  intro Q N hq hn
  have hp := zero_lt_one.trans_le hn
  have hq' := zero_lt_one.trans_le hq
  rcases le_total N (Q ^ (h + 1)) with hx|hx
  · refine ⟨spike K, by rw [spike_energy hn]; exact zero_lt_one, ?_⟩
    rw [spike_energy hn, mul_one, spike_sum hn]
    apply le_trans _ (hB Q hq)
    calc
      _ ≤ b / 2 * (N + Q ^ (h + 1)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
          (by positivity)
      _ ≤ _ := by nlinarith
  · have hc := (mul_pos hd hp).trans_le (hD N hn)
    refine ⟨fun _ => 1, by rw [ones_energy]; exact hc, ?_⟩
    rw [ones_energy]
    apply le_trans _ (ones_sum K hq N h)
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ hc.le
    apply le_trans _ (hD N hn)
    calc
      _ ≤ d / 2 * (N + Q ^ (h + 1)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
          (by positivity)
      _ ≤ _ := by nlinarith

end IdealSieve
