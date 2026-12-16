import IdealSieve.Exceptional

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## Counting points whose pairwise differences are small -/

/-- A common bound for the denominator norm and a bound for its product
with the radical norm. -/
def Budget (B A : ℝ) (I : Ideal (𝓞 K)) : Prop :=
  mass I ≤ B ∧ mass I * supportMass I ≤ A

theorem Budget.of_dvd {B A : ℝ} {I J : Ideal (𝓞 K)} (h : Budget B A J)
    (hd : I ∣ J) (hj : J ≠ 0) : Budget B A I :=
  ⟨(mass_mono hd hj).trans h.1, (mul_le_mul (mass_mono hd hj) (supportMass_mono hd hj)
    (supportMass_pos I).le (mass_nonneg J)).trans h.2⟩

theorem Budget.rectangle {B R : ℝ} {I : Ideal (𝓞 K)} (hb : mass I ≤ B)
    (hr : supportMass I ≤ R) : Budget B (B * R) I :=
  ⟨hb, mul_le_mul hb hr (supportMass_pos _).le ((mass_nonneg I).trans hb)⟩

structure Patch (s : Finset K) (B A T L : ℝ) : Prop where
  bound : ∀ x ∈ s, Budget B A (den x)
  size : ∀ x ∈ s, ∀ v : InfinitePlace K, v x ≤ L
  close : ∀ x ∈ s, ∀ y ∈ s, ∀ v : InfinitePlace K, v (x - y) * T ≤ L

theorem Patch.near {s : Finset K} {B A T L : ℝ} (hs : Patch s B A T L)
    (ht : 1 ≤ T) {x y : K} (hx : x ∈ s) (hy : y ∈ s) (v : InfinitePlace K) :
    v (x - y) ≤ L :=
  (le_mul_of_one_le_right (place_nonneg _ _) ht).trans (hs.close x hx y hy v)

theorem tuple_ceiling {s : Finset K} {B A T L C ε : ℝ} {m : ℕ}
    (hs : Patch s B A T L) (hl : 0 < L) (hb : 1 ≤ B)
    (ht : 1 ≤ T) (ha : A * B ^ ε ≤ T ^ deg K) (hc : 0 < C)
    (he : 0 < ε) (hm : 0 < m) (hε : 6 ≤ ε * m)
    {y : K} (hy : y ∈ s) (hyn : y ≠ 0) {x : Fin m → K}
    (hx : ∀ i, x i ∈ s) (hxn : ∀ i, x i ≠ 0) (hd : ∀ i, x i ≠ y)
    (hi : (∏ i, height (ratio (x i) y)) ≤
      C * mass (joint fun i => ratio (x i) y) * ∏ i, height (ratio (x i) y) ^ (ε / 4)) :
    B ≤ C * L ^ deg K * (L ^ deg K) ^ m * ((L ^ deg K) ^ (ε / 4)) ^ m := by
  have bp : 0 < B := zero_lt_one.trans_le hb
  have hU := Real.rpow_pos_of_pos bp ε
  apply scale_ceiling (pow_pos hl _) hb hε rfl
  apply multiply_savings (H := fun i => height (ratio (x i) y))
    (D := fun i => mass (den (ratio (x i) y)) * mass (num (x i)) * supportMass (den (x i)))
    (fun i => height_pos _) (fun i => mul_nonneg (mul_nonneg (mass_nonneg _) (mass_nonneg _))
      (supportMass_pos _).le) hc (pow_pos hl _) hU (by positivity) _ _ _ hi
  · exact fun i => ratio_height_upper (hd i) (hs.size _ (hx i)) (hs.near ht (hx i) hy)
      (hs.bound _ (hx i)).1 (hs.bound _ hy).1
  · exact fun i => ratio_saving (hd i) (zero_le_one.trans ht) (hs.close _ (hx i) y hy)
      ((mul_le_mul_of_nonneg_right (hs.bound _ (hx i)).2 hU.le).trans ha)
  · apply (joint_mass hm.ne' hyn hxn hd).trans
    exact mul_le_mul_of_nonneg_right (anchor_bound hyn (hs.size _ hy) (hs.bound y hy).1)
      (Finset.prod_nonneg fun _ _ => mul_nonneg (mul_nonneg (mass_nonneg _) (mass_nonneg _))
        (supportMass_pos _).le)

omit [NumberField K] in
theorem ratio_grid {s : Finset K} {m : ℕ} {P : MvPolynomial (Fin m) K} (hp : P ≠ 0)
    (hz : ∀ y ∈ s, y ≠ 0 → ∀ x : Fin m → K,
      (∀ i, x i ∈ s) → (∀ i, x i ≠ 0) → (∀ i, x i ≠ y) →
      MvPolynomial.eval (fun i => ratio (x i) y) P = 0) :
    s.card ≤ P.totalDegree + 2 := by
  let t := s.erase 0
  have ht : s.card ≤ t.card + 1 := by
    by_cases h0 : 0 ∈ s
    · exact (Finset.card_erase_add_one h0).symm.le
    · simp [t, Finset.erase_eq_of_notMem h0]
  obtain hempty | ⟨y, hy⟩ := t.eq_empty_or_nonempty
  · rw [hempty, Finset.card_empty] at ht
    omega
  obtain ⟨hyn,hys⟩ := Finset.mem_erase.mp hy
  let z := (t.erase y).image (fun x => ratio x y)
  have hcard : z.card = (t.erase y).card := by
    apply Finset.card_image_of_injOn
    exact fun u hu v hv huv =>
      ratio_inj hyn (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hv).1 huv
  have he : z.card ≤ P.totalDegree := by
    apply grid_bound hp
    intro w hw
    choose x hx hxe using fun i => Finset.mem_image.mp (hw i)
    have heq : (fun i => ratio (x i) y) = w := funext hxe
    rw [← heq]
    have hx' := fun i => Finset.mem_erase.mp (hx i)
    have hx'' := fun i => Finset.mem_erase.mp (hx' i).2
    exact hz y hys hyn x (fun i => (hx'' i).2) (fun i => (hx'' i).1) (fun i => (hx' i).1)
  have hcount := Finset.card_erase_add_one hy
  omega

theorem patch_large (jr : NumberFieldJointRadical K) {L ε : ℝ}
    (hl : 0 < L) (he : 0 < ε) :
    ∃ (B₀ : ℝ) (M : ℕ), ∀ {B A T : ℝ}, 1 ≤ B → B₀ < B → 1 ≤ T →
      A * B ^ ε ≤ T ^ deg K → ∀ s : Finset K, Patch s B A T L → s.card ≤ M := by
  obtain ⟨m, hm⟩ := exists_nat_gt (6 / ε)
  have hm' : 0 < m := by
    exact_mod_cast (show (0 : ℝ) < m from lt_trans (by positivity) hm)
  have hε : 6 ≤ ε * m := by
    rw [mul_comm]
    exact ((div_lt_iff₀ he).mp hm).le
  obtain ⟨P,C,hp,hc,hjr⟩ := jr m hm' (ε / 4) (by positivity)
  refine ⟨C * L ^ deg K * (L ^ deg K) ^ m * ((L ^ deg K) ^ (ε / 4)) ^ m,
    P.totalDegree + 2, ?_⟩
  intro B A T hb hb₀ ht ha s hs
  apply ratio_grid hp
  intro y hy hyn x hx hxn hd
  by_contra hz
  exact hb₀.not_ge (tuple_ceiling hs hl hb ht ha hc he hm' hε hy hyn hx hxn hd
    (hjr _ hz (fun i => ratio_ne_zero (hxn i) (hd i)) (fun i => ratio_ne_one hyn (hd i))))

theorem factorial_mem {B : ℝ} {I : Ideal (𝓞 K)} (hi : I ≠ 0) (hb : mass I ≤ B) :
    (⌈B⌉₊.factorial : 𝓞 K) ∈ I := by
  have hp := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi)
  have hu : I.absNorm ≤ ⌈B⌉₊ := Nat.cast_le (α := ℝ) |>.mp (hb.trans (Nat.le_ceil _))
  exact I.mem_of_dvd (Nat.cast_dvd_cast (Nat.dvd_factorial hp hu)) (Ideal.absNorm_mem I)

theorem bounded_den_finite (K : Type*) [Field K] [NumberField K] (B L : ℝ) :
    {x : K | mass (den x) ≤ B ∧ ∀ v : InfinitePlace K, v x ≤ L}.Finite := by
  let m := ⌈B⌉₊.factorial
  have hm : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  refine (Embeddings.finite_of_norm_le K ℂ (L * m)).of_injOn
    (f := fun x => x * (m : K)) ?_ (mul_left_injective₀ hm).injOn
  intro x hx
  obtain ⟨a,ha⟩ := mem_den.mp (factorial_mem (den_ne_zero x) hx.1)
  have ha' : (a : K) = x * m := by
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_natCast] using ha
  constructor
  · change IsIntegral ℤ (x * (m : K))
    rw [← ha']
    exact RingOfIntegers.isIntegral_coe a
  · intro φ
    rw [map_mul, map_natCast, norm_mul, norm_natCast]
    exact mul_le_mul_of_nonneg_right (hx.2 (InfinitePlace.mk φ)) (Nat.cast_nonneg _)

/-- A uniform bound independent of the cluster centre and of the two norm budgets. -/
theorem patch_bound (jr : NumberFieldJointRadical K) {L ε : ℝ} (hl : 0 < L) (he : 0 < ε) :
    ∃ M : ℕ, ∀ {B A T : ℝ}, 1 ≤ B → 1 ≤ T →
      A * B ^ ε ≤ T ^ deg K → ∀ s : Finset K, Patch s B A T L → s.card ≤ M := by
  obtain ⟨B₀,M,hM⟩ := patch_large jr hl he
  let F := bounded_den_finite K B₀ L
  refine ⟨max M F.toFinset.card, ?_⟩
  intro B A T hb ht ha s hs
  rcases le_or_gt B B₀ with h₀ | h₀
  · apply le_max_of_le_right
    exact Finset.card_le_card fun x hx => F.mem_toFinset.mpr
      ⟨(hs.bound x hx).1.trans h₀, hs.size x hx⟩
  · exact le_max_of_le_left (hM hb h₀ ht ha s hs)

end IdealSieve
