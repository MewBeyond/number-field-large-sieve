import IdealSieve.Powers

noncomputable section

open NumberField
open scoped Classical

namespace IdealSieve

variable {K : Type*} [Field K] [NumberField K]

/-! ## All frequencies killed by an ideal, including nonprincipal ideals -/

def killed (I : Ideal (𝓞 K)) :=
  (bounded_conductor_finite K (mass I)).toFinset.filter fun α => conductor α ∣ I

theorem mem_killed {I : Ideal (𝓞 K)} (hi : I ≠ 0) {α : Freq K} :
    α ∈ killed I ↔ conductor α ∣ I := by
  rw [killed, Finset.mem_filter, Set.Finite.mem_toFinset]
  exact and_iff_right_of_imp fun h => mass_mono h hi

theorem project_killed {I : Ideal (𝓞 K)} (hi : I ≠ 0) (x : K) :
    project x ∈ killed I ↔ x ∈ codifferent K / (I : Fr K) := by
  rw [mem_killed hi, Ideal.dvd_iff_le, FractionalIdeal.mem_div_iff_of_nonzero
    (FractionalIdeal.coeIdeal_ne_zero.mpr hi)]
  constructor
  · intro h y hy
    obtain ⟨a,ha,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
    exact mem_conductor_project.mp (h ha)
  · intro h b hb
    exact mem_conductor_project.mpr (h _ (FractionalIdeal.mem_coeIdeal_of_mem _ hb))

theorem codifferent_ne_zero (K : Type*) [Field K] [NumberField K] :
    codifferent K ≠ 0 := by
  intro h
  have he : (1 : Fr K) ≤ 0 := h ▸ integer_le_codifferent
  exact one_ne_zero (le_antisymm he bot_le)

theorem killed_model {I : Ideal (𝓞 K)} (hi : I ≠ 0) :
    ∃ (J : Ideal (𝓞 K)) (f : 𝓞 K →ₗ[𝓞 K] Freq K),
      J ≠ 0 ∧ LinearMap.ker f = J * I ∧ f '' (J : Set (𝓞 K)) = (killed I : Set (Freq K)) := by
  have hi' : (I : Fr K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hi
  obtain ⟨a,J,ha,hJ⟩ := FractionalIdeal.exists_eq_spanSingleton_mul
    (codifferent K / (I : Fr K))
  let t := (algebraMap (𝓞 K) K a)⁻¹
  have ht : t ≠ 0 := inv_ne_zero (mt (map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mp ha)
  have hD : codifferent K = line t * ((J * I : Ideal (𝓞 K)) : Fr K) := by
    rw [FractionalIdeal.coeIdeal_mul, ← mul_assoc]
    change codifferent K = (line t * (J : Fr K)) * _
    rw [show line t * (J : Fr K) = _ from hJ.symm, div_mul_cancel₀ _ hi']
  let f := project.comp (LinearMap.toSpanSingleton (𝓞 K) K t)
  have hf (b : 𝓞 K) : f b = project (t * b) := by
    simp only [f, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, Algebra.smul_def]
    rw [mul_comm]
  refine ⟨J,f,?_,?_,?_⟩
  · intro hj
    simp [hj] at hD
    exact codifferent_ne_zero K hD
  · ext b
    rw [LinearMap.mem_ker, hf, project_eq_zero, hD, line, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨c,hc,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
      have : b = c := IsFractionRing.injective (𝓞 K) K (mul_left_cancel₀ ht he)
      exact this.symm ▸ hc
    · intro hb
      exact ⟨_, FractionalIdeal.mem_coeIdeal_of_mem _ hb, rfl⟩
  · ext α
    constructor
    · rintro ⟨b,hb,rfl⟩
      rw [hf, Finset.mem_coe, project_killed hi, hJ, FractionalIdeal.mem_singleton_mul]
      exact ⟨_, FractionalIdeal.mem_coeIdeal_of_mem _ hb, rfl⟩
    · obtain ⟨x,rfl⟩ := project_surjective α
      rw [Finset.mem_coe, project_killed hi, hJ, FractionalIdeal.mem_singleton_mul]
      rintro ⟨y,hy,rfl⟩
      obtain ⟨b,hb,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
      exact ⟨b,hb,hf b⟩

/-- The quotient $(\mathfrak D^{-1}/I)/\mathfrak D^{-1}$ has cardinality $NI$. -/
theorem killed_card {I : Ideal (𝓞 K)} (hi : I ≠ 0) : (killed I).card = I.absNorm := by
  obtain ⟨J,f,hj,hker,himage⟩ := killed_model hi
  let T := J * I
  let g := T.liftQ f hker.ge
  have hg : Function.Injective g :=
    LinearMap.ker_eq_bot.mp (T.ker_liftQ_eq_bot f hker.ge hker.le)
  have he : g '' ((Submodule.map T.mkQ J) : Set (𝓞 K ⧸ T)) = ↑(killed I) := by
    rw [← himage]
    change g '' (T.mkQ '' (J : Set (𝓞 K))) = _
    rw [Set.image_image]
    rfl
  have he' : Set.BijOn g (↑(Submodule.map T.mkQ J)) ↑(killed I) :=
    ⟨Set.mapsTo_iff_image_subset.mpr he.le, hg.injOn, he.ge⟩
  have hn := Nat.card_congr (Set.BijOn.equiv g he')
  have hn' : Nat.card ↥(Submodule.map T.mkQ J) = (killed I).card :=
    hn.trans ((Nat.card_coe_set_eq _).trans (Set.ncard_coe_finset _))
  have hm := Submodule.card_quotient_mul_card_quotient J T (Ideal.mul_le_right)
  have ha : Nat.card (𝓞 K ⧸ T) = J.absNorm * I.absNorm := by
    rw [← map_mul, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [ha, hn'] at hm
  change (killed I).card * J.absNorm = _ at hm
  rw [mul_comm] at hm
  exact mul_left_cancel₀ (mt Ideal.absNorm_eq_zero_iff.mp hj) hm

end IdealSieve
