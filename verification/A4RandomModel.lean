import LeanPapers.DirectSums.Risk.RandomRealProbabilityAlgebra
import Flypitch4.Summary

open LeanPapers.DirectSums.Risk
open MeasureTheory Set Filter
open scoped bSet Flypitch Cardinal

noncomputable section

instance randomRealAlgebraFlypitchInstance (I : Type) : NontrivialCompleteBooleanAlgebra (RandomRealProbabilityAlgebra I) where
  toCompleteBooleanAlgebra := inferInstance
  bot_lt_top := bot_lt_top

def randomBooleanModelOfZFC (I : Type) :=
  bSet_models_ZFC (β := RandomRealProbabilityAlgebra I)

private def bitEvent {I : Type} (i : I) (n : ℕ) : Set (I → ℕ → Bool) := {ω | ω i n = true}

private theorem measurableSet_bitEvent {I : Type} (i : I) (n : ℕ) : MeasurableSet (bitEvent i n) :=
  (MeasurableSet.singleton true).preimage ((measurable_pi_apply n).comp (measurable_pi_apply i))

private def bitValue {I : Type} (i : I) (n : ℕ) : RandomRealProbabilityAlgebra I :=
  MeasurableEventGerm.ofSet (bitEvent i n) (measurableSet_bitEvent i n)

/-- The Boolean name for the subset of naturals coded by the i-th stream. -/
def randomRealName {I : Type} (i : I) : bSet (RandomRealProbabilityAlgebra I) :=
  bSet.set_of_indicator (u := bSet.omega) (fun n => bitValue i n.down)

theorem randomRealName_subset_omega {I : Type} (i : I) :
    (⊤ : RandomRealProbabilityAlgebra I) ≤ randomRealName i ⊆ᴮ bSet.omega :=
  bSet.check_set_of_indicator_subset

theorem randomRealName_bit {I : Type} (i : I) (n : ℕ) :
    (bSet.of_nat n ∈ᴮ randomRealName i) = bitValue i n := by
  rw [bSet.mem_unfold]
  change (⨆ j : ULift ℕ, bitValue i j.down ⊓
    (bSet.of_nat n =ᴮ (bSet.of_nat j.down : bSet (RandomRealProbabilityAlgebra I)))) = _
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases hj : j.down = n
    · rw [hj]
      exact inf_le_left
    · have hbot : (bSet.of_nat n =ᴮ (bSet.of_nat j.down : bSet (RandomRealProbabilityAlgebra I))) = ⊥ :=
        bSet.check_bv_eq_bot_of_not_equiv (PSet.ofNat_inj (Ne.symm hj))
      rw [hbot,inf_bot_eq]
      exact bot_le
  · exact le_iSup_of_le (ULift.up n) (le_inf le_rfl bSet.bv_refl)

private theorem nameEquality_reads_bit {I : Type} (i j : I) (n : ℕ) :
    (randomRealName i =ᴮ randomRealName j) ⊓ bitValue i n ≤ bitValue j n := by
  rw [← randomRealName_bit i n,← randomRealName_bit j n]
  exact bSet.mem_congr bSet.bv_refl inf_le_left inf_le_right

/-- Two different coordinate names have equality Boolean value bottom. -/
theorem randomRealName_distinct {I : Type} {i j : I} (hij : i ≠ j) :
    (randomRealName i =ᴮ randomRealName j) = ⊥ := by
  let μ := randomRealProductMeasure I
  let e := (randomRealName i =ᴮ randomRealName j)
  obtain ⟨A,hA,hEq⟩ := e.property
  have he : (MeasurableEventGerm.ofSet A hA : RandomRealProbabilityAlgebra I) = e := Subtype.ext hEq
  have hBit (n : ℕ) : ∀ᵐ ω ∂μ, ω ∈ A → ω i n = ω j n := by
    have hi : (MeasurableEventGerm.ofSet (A ∩ bitEvent i n) (hA.inter (measurableSet_bitEvent i n)) :
        RandomRealProbabilityAlgebra I) ≤ bitValue j n := by
      change MeasurableEventGerm.ofSet A hA ⊓ bitValue i n ≤ bitValue j n
      rw [he]
      exact nameEquality_reads_bit i j n
    have hj : (MeasurableEventGerm.ofSet (A ∩ bitEvent j n) (hA.inter (measurableSet_bitEvent j n)) :
        RandomRealProbabilityAlgebra I) ≤ bitValue i n := by
      change MeasurableEventGerm.ofSet A hA ⊓ bitValue j n ≤ bitValue i n
      rw [he]
      unfold e
      rw [bSet.bv_eq_symm]
      exact nameEquality_reads_bit j i n
    have hI := (MeasurableEventGerm.ofSet_le_iff (μ := μ) _ _).mp hi
    have hJ := (MeasurableEventGerm.ofSet_le_iff (μ := μ) _ _).mp hj
    filter_upwards [hI,hJ] with ω hIω hJω hω
    have h₁ : ω i n = true → ω j n = true := fun h => hIω ⟨hω,h⟩
    have h₂ : ω j n = true → ω i n = true := fun h => hJω ⟨hω,h⟩
    exact Bool.eq_iff_iff.mpr ⟨h₁,h₂⟩
  have hEqAE : ∀ᵐ ω ∂μ, ∀ n : ℕ, ω ∈ A → ω i n = ω j n := ae_all_iff.mpr hBit
  have hZero : μ A = 0 := by
    have hOutside : ∀ᵐ ω ∂μ, ω ∉ A := by
      filter_upwards [hEqAE,randomRealCoordinates_ae_distinct hij] with ω hEqω hNe hω
      exact hNe (funext fun n => hEqω n hω)
    simpa only [ae_iff,not_not] using hOutside
  change e = ⊥
  rw [← he]
  exact (MeasurableEventGerm.ofSet_eq_bot_iff hA).mpr hZero

/-- The Boolean membership values of any name on the standard naturals can
all be represented on the same countable set of product coordinates. -/
theorem randomSubsetName_has_countable_support {I : Type} (name : bSet (RandomRealProbabilityAlgebra I)) :
    ∃ S : Set I, S.Countable ∧
      ∃ B : ℕ → Set (S → ℕ → Bool), ∃ hB : ∀ k, MeasurableSet (B k),
        ∀ k : ℕ, (MeasurableEventGerm.ofSet (S.restrict ⁻¹' B k)
          ((hB k).preimage (measurable_pi_iff.mpr (fun i : S => measurable_pi_apply i.val))) :
            RandomRealProbabilityAlgebra I) = (bSet.of_nat k ∈ᴮ name) :=
  MeasurableEventGerm.exists_countable_coordinate_representatives (fun k : ℕ => bSet.of_nat k ∈ᴮ name)

private noncomputable def readSupportedBits {I : Type} {S : Set I}
    (B : ℕ → Set (S → ℕ → Bool)) (v : S → ℕ → Bool) (k : ℕ) : Bool :=
  @decide (v ∈ B k) (Classical.propDecidable _)

/-- Interpret the membership bits of a Boolean name as a code for an
externally supplied measurable relation with null sections. Every fresh
coordinate avoids that relation with Boolean value one. -/
theorem randomSubsetName_fresh_null_sections {I : Type} (name : bSet (RandomRealProbabilityAlgebra I))
    (R : Set ((ℕ → Bool) × (ℕ → Bool))) (hR : MeasurableSet R)
    (hNull : ∀ code, fairBinaryRealMeasure (Prod.mk code ⁻¹' R) = 0) :
    ∃ S : Set I, S.Countable ∧
      ∃ B : ℕ → Set (S → ℕ → Bool), ∃ hB : ∀ k, MeasurableSet (B k),
        (∀ k : ℕ, (MeasurableEventGerm.ofSet (S.restrict ⁻¹' B k)
          ((hB k).preimage (measurable_pi_iff.mpr (fun i : S => measurable_pi_apply i.val))) :
            RandomRealProbabilityAlgebra I) = (bSet.of_nat k ∈ᴮ name)) ∧
        ∀ j : I, j ∉ S → ∃ hA : MeasurableSet ((fun ω => (readSupportedBits B (S.restrict ω),ω j)) ⁻¹' R),
          (MeasurableEventGerm.ofSet _ hA : RandomRealProbabilityAlgebra I) = ⊥ := by
  obtain ⟨S,hS,B,hB,hRead⟩ := randomSubsetName_has_countable_support name
  refine ⟨S,hS,B,hB,hRead,fun j hj => ?_⟩
  let decode : (S → ℕ → Bool) → ℕ → Bool := readSupportedBits B
  have hDecode : Measurable decode := by
    apply measurable_pi_iff.mpr
    intro k
    exact Measurable.ite (hB k) measurable_const measurable_const
  let C := (fun p : (S → ℕ → Bool) × (ℕ → Bool) => (decode p.1,p.2)) ⁻¹' R
  have hC : MeasurableSet C := hR.preimage ((hDecode.comp measurable_fst).prodMk measurable_snd)
  have hSNull : ∀ᵐ v ∂randomRealProductMeasure S, fairBinaryRealMeasure (Prod.mk v ⁻¹' C) = 0 :=
    ae_of_all _ (fun v => hNull (decode v))
  have h := randomRealFresh_null_event_eq_bot S j hj hC hSNull
  exact ⟨_,h⟩

/-- The countable chain condition in Flypitch's forcing interface. -/
theorem randomRealProbabilityAlgebra_CCC (I : Type) : CCC (RandomRealProbabilityAlgebra I) := by
  intro J p hPos hDisjoint
  have h : Countable J := MeasurableEventGerm.countable_antichain p (fun j => (hPos j).ne')
    (fun a b hab => disjoint_iff_inf_le.mpr (hDisjoint a b hab))
  letI := h
  exact Cardinal.mk_le_aleph0

/-- Preservation of a ground-model cardinal comparison for a regular
target. The proof applies the countable chain condition of this actual
probability algebra to any proposed Boolean-valued surjection. -/
theorem randomModel_small_no_surjection (I : Type) {x y : PSet.{0}}
    (hInf : ℵ₀ ≤ #x.Type) (hLt : #x.Type < #y.Type) (hReg : (#y.Type).ord.cof = #y.Type)
    (hInj : ∀ i j, i ≠ j → ¬ PSet.Equiv (y.Func i) (y.Func j)) (hY : ∃ z, z ∈ y) :
    bSet.surjects_onto (bSet.check x : bSet (RandomRealProbabilityAlgebra I)) (bSet.check y) = ⊥ := by
  apply le_antisymm _ bot_le
  by_contra hn
  have hp := bot_lt_iff_not_le_bot.mpr hn
  obtain ⟨f,hf⟩ := bSet.AE_of_check_larger_than_check' hp le_rfl hY
  choose g hg using hf
  obtain ⟨ξ,hξ⟩ := bSet.uncountable_fiber_of_regular' (#x.Type) (#y.Type) hInf hLt hReg
    x.Type rfl y.Type rfl g
  exact bSet.not_CCC_of_uncountable_fiber x y hInf hLt hInj f g hg ⟨ξ,hξ⟩
    (randomRealProbabilityAlgebra_CCC I)

/-- The equivalent no-injection formulation of the same cardinal bound. -/
theorem randomModel_ground_cardinal_lt (I : Type) {x y : PSet.{0}}
    (hInf : ℵ₀ ≤ #x.Type) (hLt : #x.Type < #y.Type) (hReg : (#y.Type).ord.cof = #y.Type)
    (hInj : ∀ i j, i ≠ j → ¬ PSet.Equiv (y.Func i) (y.Func j)) (hY : ∃ z, z ∈ y) :
    bSet.larger_than (bSet.check x : bSet (RandomRealProbabilityAlgebra I)) (bSet.check y) = ⊥ := by
  apply le_antisymm _ bot_le
  have hn : (⊤ : RandomRealProbabilityAlgebra I) ≤ bSet.exists_mem (bSet.check y) := bSet.check_exists_mem hY
  have hs := bSet.surjects_onto_of_larger_than_and_exists_mem
    (Γ := bSet.larger_than (bSet.check x : bSet (RandomRealProbabilityAlgebra I)) (bSet.check y))
    le_rfl (le_top.trans hn)
  simpa only [randomModel_small_no_surjection I hInf hLt hReg hInj hY] using hs

private def ordinalRandomName {η : Ordinal.{0}} (i :
    (bSet.check (PSet.ordinalMk η) : bSet (RandomRealProbabilityAlgebra (PSet.ordinalMk η).Type)).type) :=
  randomRealName (bSet.check_cast i)

private theorem ordinalRandomName_congr {η : Ordinal.{0}} (i j :
    (bSet.check (PSet.ordinalMk η) : bSet (RandomRealProbabilityAlgebra (PSet.ordinalMk η).Type)).type) :
    let x := (bSet.check (PSet.ordinalMk η) : bSet (RandomRealProbabilityAlgebra (PSet.ordinalMk η).Type))
    (x.func i =ᴮ x.func j) ≤ (ordinalRandomName i =ᴮ ordinalRandomName j) := by
  dsimp only
  by_cases hij : i = j
  · subst j
    exact bSet.bv_refl
  have hij' : bSet.check_cast i ≠ bSet.check_cast j := by
    intro he
    apply hij
    have h := congrArg (@bSet.check_cast_symm (RandomRealProbabilityAlgebra (PSet.ordinalMk η).Type) _ (PSet.ordinalMk η)) he
    simpa [bSet.check_cast_symm,bSet.check_cast] using h
  rw [bSet.check_func,bSet.check_func,bSet.check_bv_eq_bot_of_not_equiv (PSet.ordinalMk_inj η _ _ hij')]
  exact bot_le

/-- The actual named function mapping each ground ordinal to its random real. -/
def ordinalRandomFamily (η : Ordinal.{0}) : bSet (RandomRealProbabilityAlgebra (PSet.ordinalMk η).Type) :=
  bSet.functionMk (ordinalRandomName (η := η)) ordinalRandomName_congr

/-- Internally to the random Boolean model this function maps the checked
ordinal injectively into the powerset of the natural numbers. -/
theorem ordinalRandomFamily_injective (η : Ordinal.{0}) :
    (⊤ : RandomRealProbabilityAlgebra (PSet.ordinalMk η).Type) ≤
      bSet.is_func' (bSet.check (PSet.ordinalMk η)) (bSet.bv_powerset bSet.omega) (ordinalRandomFamily η) ⊓
      bSet.is_inj (ordinalRandomFamily η) := by
  apply le_inf
  · apply le_inf
    · exact bSet.functionMk_is_func _ ordinalRandomName_congr
    · apply le_iInf
      intro u
      rw [← deduction,top_inf_eq,bSet.mem_unfold]
      apply iSup_le
      intro i
      rw [bSet.check_bval_top,top_inf_eq]
      apply le_iSup_of_le (ordinalRandomName i)
      apply le_inf
      · exact le_top.trans (bSet.bv_powerset_spec.mp (randomRealName_subset_omega _))
      · have hm := @bSet.functionMk_self (RandomRealProbabilityAlgebra (PSet.ordinalMk η).Type) _
          (bSet.check (PSet.ordinalMk η)) ordinalRandomName ordinalRandomName_congr i
        rw [bSet.check_bval_top] at hm
        exact bSet.bv_rw' (H := le_refl _) (ϕ := fun z => bSet.pair z (ordinalRandomName i) ∈ᴮ ordinalRandomFamily η)
          (h_congr := bSet.B_ext_pair_mem_left) (H_new := le_top.trans hm)
  · apply bSet.functionMk_inj_of_inj _ ordinalRandomName_congr
    intro i j hij
    have he : bSet.check_cast i ≠ bSet.check_cast j := by
      intro hc
      apply hij
      have h := congrArg (@bSet.check_cast_symm (RandomRealProbabilityAlgebra (PSet.ordinalMk η).Type) _ (PSet.ordinalMk η)) hc
      simpa [bSet.check_cast_symm,bSet.check_cast] using h
    exact (randomRealName_distinct he).le

/-- The random-real algebra preserves the comparison of ω with ω₁. -/
theorem randomModel_omega_lt_aleph_one (I : Type) :
    (⊤ : RandomRealProbabilityAlgebra I) ≤
      (bSet.larger_than bSet.omega (bSet.check (PSet.card_ex (Cardinal.aleph 1))))ᶜ := by
  have hX := PSet.mk_omega_eq_mk_omega
  have hY : #((PSet.card_ex (Cardinal.aleph 1)).Type) = Cardinal.aleph 1 :=
    PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 1)
  have h := randomModel_ground_cardinal_lt I (x := PSet.omega) (y := PSet.card_ex (Cardinal.aleph 1))
    (hX ▸ le_rfl) (by rw [hX,hY]; exact Cardinal.aleph0_lt_aleph_one)
    (by rw [hY]; exact PSet.is_regular_aleph_one.cof_ord)
    (fun i j hij => PSet.ordinalMk_inj _ i j hij) (PSet.exists_mem_of_regular PSet.is_regular_aleph_one)
  rw [show bSet.larger_than bSet.omega (bSet.check (PSet.card_ex (Cardinal.aleph 1))) =
    (⊥ : RandomRealProbabilityAlgebra I) from h,compl_bot]

/-- The ground-model ω₁ is the internal least uncountable ordinal. -/
theorem randomModel_aleph_one_preserved (I : Type) :
    (⊤ : RandomRealProbabilityAlgebra I) ≤
      bSet.check (PSet.card_ex (Cardinal.aleph 1)) =ᴮ bSet.aleph_one :=
  bSet.aleph_one_check_is_aleph_one_of_omega_lt (randomModel_omega_lt_aleph_one I)

/-- The two ground uncountable cardinals used for A.4 stay separated. -/
theorem randomModel_aleph_one_lt_aleph_two (I : Type) :
    (⊤ : RandomRealProbabilityAlgebra I) ≤
      (bSet.larger_than (bSet.check (PSet.card_ex (Cardinal.aleph 1)))
        (bSet.check (PSet.card_ex (Cardinal.aleph 2))))ᶜ := by
  have h₁ : #((PSet.card_ex (Cardinal.aleph 1)).Type) = Cardinal.aleph 1 :=
    PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 1)
  have h₂ : #((PSet.card_ex (Cardinal.aleph 2)).Type) = Cardinal.aleph 2 :=
    PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 2)
  rw [randomModel_ground_cardinal_lt I (x := PSet.card_ex (Cardinal.aleph 1))
      (y := PSet.card_ex (Cardinal.aleph 2)) (h₁.symm ▸ Cardinal.aleph0_le_aleph 1)
      (by rw [h₁,h₂]; exact PSet.aleph_one_lt_aleph_two)
      (by rw [h₂]; exact PSet.is_regular_aleph_two.cof_ord)
      (fun i j hij => PSet.ordinalMk_inj _ i j hij) (PSet.exists_mem_of_regular PSet.is_regular_aleph_two),compl_bot]

/-- The actual random real model with ℵ₂ coordinates forces the negation
of CH. This uses its named random reals and its own countable chain condition. -/
theorem randomModel_aleph_two_forces_not_CH :
    (⊤ : RandomRealProbabilityAlgebra (PSet.card_ex (Cardinal.aleph 2)).Type) ≤ (bSet.CH)ᶜ := by
  simp only [bSet.CH,compl_compl]
  let I := (PSet.card_ex (Cardinal.aleph 2)).Type
  exact le_iSup_of_le (bSet.check (PSet.card_ex (Cardinal.aleph 1)))
    (le_inf (bSet.Ord_card_ex (Cardinal.aleph 1)) (le_iSup_of_le (bSet.check (PSet.card_ex (Cardinal.aleph 2)))
      (le_inf (le_inf (randomModel_omega_lt_aleph_one I) (randomModel_aleph_one_lt_aleph_two I))
        (le_iSup_of_le (ordinalRandomFamily (Cardinal.aleph 2).ord)
          (ordinalRandomFamily_injective (Cardinal.aleph 2).ord)))))

#print axioms randomBooleanModelOfZFC
#print axioms independence_of_CH
#print axioms randomRealName_subset_omega
#print axioms randomRealName_bit
#print axioms randomRealName_distinct
#print axioms randomSubsetName_has_countable_support
#print axioms randomSubsetName_fresh_null_sections
#print axioms randomRealProbabilityAlgebra_CCC
#print axioms randomModel_aleph_one_preserved
#print axioms ordinalRandomFamily_injective
#print axioms randomModel_aleph_two_forces_not_CH
