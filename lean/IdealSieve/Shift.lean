import IdealSieve.Families

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Translating the integral frequencies into the positive grid -/

theorem coord_width {R : ℝ} (hr : 0 ≤ R) {n m : 𝓞 K}
    (hd : ∀ v : InfinitePlace K, v ((n : K) - m) ≤ 2 * R) (i : Index K) :
    ((integralCoords K n i : ℝ) - (integralCoords K m i : ℝ)) ≤ traceSize K * (2 * R) := by
  have h := integer_coord_bound (n := n - m) (by positivity : 0 ≤ 2 * R) hd i
  rw [map_sub, Pi.sub_apply, Int.cast_sub] at h
  exact (le_abs_self _).trans h

theorem box_width {w : Centre K} {N : ℝ} (hn : 1 ≤ N)
    {s : Finset (𝓞 K)} (hs : s ⊆ box w N) {n m : 𝓞 K} (hn' : n ∈ s) (hm : m ∈ s)
    (i : Index K) :
    ((integralCoords K n i : ℝ) - (integralCoords K m i : ℝ)) ≤
      traceSize K * (2 * radius K N) :=
  coord_width (zero_le_one.trans (radius_one_le K hn))
    (fun v => place_near (mem_box.mp (hs hn') v) (mem_box.mp (hs hm) v)) i

theorem shift_grid {L : ℕ} (hl : 0 < L) (s : Finset (𝓞 K))
    (hd : ∀ n ∈ s, ∀ m ∈ s, ∀ i : Index K,
      (integralCoords K n i : ℝ) - (integralCoords K m i : ℝ) < L) :
    ∃ (a : 𝓞 K → Grid (Index K) L) (u : Index K → ℤ), Set.InjOn a s ∧
      ∀ n ∈ s, ∀ i, ((a n i).val : ℤ) + u i = integralCoords K n i := by
  obtain h0 | hne := s.eq_empty_or_nonempty
  · refine ⟨fun _ _ => ⟨0, hl⟩, 0, ?_⟩
    simp [h0]
  choose m hm hm' using fun i => s.exists_min_image (fun n => integralCoords K n i) hne
  let u := fun i => integralCoords K (m i) i
  let j := fun n i => (integralCoords K n i - u i).toNat
  have hj (n : 𝓞 K) (hn : n ∈ s) (i : Index K) :
      (j n i : ℤ) = integralCoords K n i - u i :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hm' i n hn))
  have hj' (n : 𝓞 K) (hn : n ∈ s) (i : Index K) : j n i < L := by
    have h : integralCoords K n i - u i < (L : ℤ) := by
      unfold u
      exact_mod_cast hd n hn (m i) (hm i) i
    rw [← hj n hn i] at h
    exact_mod_cast h
  let a : 𝓞 K → Grid (Index K) L := fun n i =>
    if hn : n ∈ s then ⟨j n i, hj' n hn i⟩ else ⟨0,hl⟩
  have ha (n : 𝓞 K) (hn : n ∈ s) (i : Index K) :
      ((a n i).val : ℤ) + u i = integralCoords K n i := by
    simp only [a, dif_pos hn, hj n hn i, sub_add_cancel]
  refine ⟨a,u,?_,ha⟩
  intro n hn m' hm'' h
  apply (integralCoords K).injective
  funext i
  rw [← ha n hn i, ← ha m' hm'' i, h]

theorem character_dot (α : Freq K) (n : 𝓞 K) :
    character α n = phase (∑ j, (integralCoords K n j : ℝ) * point α j) := by
  have h := character_project (reduced α) n
  rw [project_reduced, trace_dot, Rat.cast_sum] at h
  simp only [Rat.cast_mul, Rat.cast_intCast] at h
  exact h

theorem transform_shift {L : ℕ} (s : Finset (𝓞 K)) (c : 𝓞 K → ℂ) (α : Freq K)
    (a : 𝓞 K → Grid (Index K) L) (u : Index K → ℤ)
    (ha : ∀ n ∈ s, ∀ i, ((a n i).val : ℤ) + u i = integralCoords K n i) :
    ‖transform s c α‖ = ‖∑ n ∈ s, c n * wave (a n) (point α)‖ := by
  let t := ∑ i, (u i : ℝ) * point α i
  have h : transform s c α = (∑ n ∈ s, c n * wave (a n) (point α)) * phase t := by
    rw [transform, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    rw [character_dot, mul_assoc, wave, ← phase_sum, ← phase_add, ← Finset.sum_add_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [← ha n hn i, Int.cast_add, Int.cast_natCast, add_mul]
  rw [h, norm_mul, norm_phase, mul_one]

end IdealSieve
