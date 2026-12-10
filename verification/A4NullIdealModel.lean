import A4CodedCoverCardinals
import A4CountableNullNames

/-! The two sides of the cylinder-code null ideal gap in one random model. -/

open LeanPapers.DirectSums.Risk
open Set Lattice
open scoped bSet Flypitch Cardinal

noncomputable section

private abbrev smallOrdinal := PSet.card_ex (Cardinal.aleph 1)
private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev RandomAlgebra := RandomRealProbabilityAlgebra Coordinates
private abbrev Name := bSet RandomAlgebra
private abbrev checkedSmall : Name := bSet.check smallOrdinal

private theorem card_smallOrdinal : #smallOrdinal.Type = Cardinal.aleph 1 :=
  PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 1)

private theorem card_coordinates : #Coordinates = Cardinal.aleph 2 :=
  PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 2)

private theorem small_lt_coordinates : #smallOrdinal.Type < #Coordinates := by
  rw [card_smallOrdinal,card_coordinates]
  exact PSet.aleph_one_lt_aleph_two

private theorem uncountable_coordinates : (ℵ₀ : Cardinal) < #Coordinates := by
  have hUncountable : (ℵ₀ : Cardinal) < #smallOrdinal.Type := by
    rw [card_smallOrdinal]
    exact Cardinal.aleph0_lt_aleph_one
  exact hUncountable.trans small_lt_coordinates

private def smallEmbedding : smallOrdinal.Type ↪ Coordinates :=
  Classical.choice ((Cardinal.le_def _ _).mp small_lt_coordinates.le)

private def smallCoordinate (i : checkedSmall.type) : Coordinates := smallEmbedding (bSet.check_cast i)

private theorem smallCoordinate_injective : Function.Injective smallCoordinate := by
  intro i j h
  have he := smallEmbedding.injective h
  have he' := congrArg (@bSet.check_cast_symm RandomAlgebra _ smallOrdinal) he
  simpa [bSet.check_cast_symm,bSet.check_cast] using he'

/-- A name of a set of distinct random binary reals, indexed by ground-model ω₁. -/
def randomSmallFamily : Name := bSet.check'' (fun i => randomRealName (smallCoordinate i))

private theorem randomSmallFamily_func_ne {i j : checkedSmall.type} (hij : i ≠ j) :
    (randomSmallFamily.func i =ᴮ randomSmallFamily.func j) = ⊥ :=
  randomRealName_distinct (fun h => hij (smallCoordinate_injective h))

theorem randomSmallFamily_subset :
    (⊤ : RandomAlgebra) ≤ randomSmallFamily ⊆ᴮ bSet.bv_powerset bSet.omega := by
  rw [bSet.subset_unfold]
  apply le_iInf
  intro i
  rw [← deduction]
  exact le_top.trans (bSet.bv_powerset_spec.mp (randomRealName_subset_omega (smallCoordinate i)))

/-- The family is small internally, witnessed by an actual function name. -/
theorem randomSmallFamily_injects_omegaOne : (⊤ : RandomAlgebra) ≤ bSet.injects_into randomSmallFamily checkedSmall := by
  let F : randomSmallFamily.type → checkedSmall.type := id
  let enabled : randomSmallFamily.type → RandomAlgebra := fun _ => ⊤
  have hExt (i j : randomSmallFamily.type) {Γ : RandomAlgebra}
      (h : Γ ≤ randomSmallFamily.func i =ᴮ randomSmallFamily.func j) :
      Γ ≤ checkedSmall.func (F i) =ᴮ checkedSmall.func (F j) := by
    by_cases hij : i = j
    · subst j
      exact le_top.trans bSet.bv_refl
    · exact (h.trans (randomSmallFamily_func_ne hij).le).trans bot_le
  have hMem (i : randomSmallFamily.type) {Γ : RandomAlgebra} (_ : Γ ≤ randomSmallFamily.bval i) :
      Γ ≤ checkedSmall.bval (F i) ∧ Γ ≤ enabled i := by
    change Γ ≤ (bSet.check smallOrdinal : Name).bval (F i) ∧ Γ ≤ ⊤
    rw [bSet.check_bval_top]
    exact ⟨le_top,le_top⟩
  have hInj (i j : randomSmallFamily.type) {Γ : RandomAlgebra}
      (h : Γ ≤ checkedSmall.func (F i) =ᴮ checkedSmall.func (F j)) :
      Γ ≤ randomSmallFamily.func i =ᴮ randomSmallFamily.func j := by
    by_cases hij : i = j
    · subst j
      exact le_top.trans bSet.bv_refl
    have he : bSet.check_cast (F i) ≠ bSet.check_cast (F j) := by
      intro he
      have he' := congrArg (@bSet.check_cast_symm RandomAlgebra _ smallOrdinal) he
      apply hij
      simpa [F,bSet.check_cast_symm,bSet.check_cast] using he'
    change Γ ≤ (bSet.check smallOrdinal : Name).func (F i) =ᴮ (bSet.check smallOrdinal : Name).func (F j) at h
    rw [bSet.check_func,bSet.check_func] at h
    have hNe : ¬ PSet.Equiv (smallOrdinal.Func (bSet.check_cast (F i)))
        (smallOrdinal.Func (bSet.check_cast (F j))) := PSet.ordinalMk_inj _ _ _ he
    rw [bSet.check_bv_eq_bot_of_not_equiv hNe] at h
    exact h.trans bot_le
  exact le_iSup_of_le (bSet.functionMk' F enabled hExt hMem)
    (le_inf (bSet.is_func'_of_is_function (bSet.functionMk'_is_function F enabled hExt hMem))
      (bSet.functionMk'_is_inj F enabled hExt hMem hInj))

/-- Every valid cylinder code fails to cover the named ω₁-sized family. -/
theorem randomSmallFamily_not_coded_null (c : Name) :
    randomNullCodeValid c ⊓
      (⨅ z : Name, (z ∈ᴮ randomSmallFamily) ⟹ randomNullCodeCovers c z) = ⊥ := by
  obtain ⟨S,hS,hAvoid⟩ := randomNullCode_fresh c
  have hOutside : ∃ i : checkedSmall.type, smallCoordinate i ∉ S := by
    by_contra! hAll
    haveI : Countable S := hS.to_subtype
    let g : checkedSmall.type ↪ S :=
      ⟨fun i => ⟨smallCoordinate i,hAll i⟩,
        by
          intro i j h
          exact smallCoordinate_injective (congrArg Subtype.val h)⟩
    haveI : Countable checkedSmall.type := g.countable
    have hle : #(checkedSmall.type) ≤ ℵ₀ := Cardinal.mk_le_aleph0
    change #(bSet.check smallOrdinal : Name).type ≤ ℵ₀ at hle
    rw [bSet.check_type'] at hle
    rw [card_smallOrdinal] at hle
    exact Cardinal.aleph0_lt_aleph_one.not_ge hle
  obtain ⟨i,hi⟩ := hOutside
  let z := randomRealName (smallCoordinate i)
  let Γ := randomNullCodeValid c ⊓ (⨅ y : Name, (y ∈ᴮ randomSmallFamily) ⟹ randomNullCodeCovers c y)
  have hz : (⊤ : RandomAlgebra) ≤ z ∈ᴮ randomSmallFamily :=
    bSet.mem_mk'' (x := randomSmallFamily) (a := i) le_rfl
  have hImp : Γ ≤ (z ∈ᴮ randomSmallFamily) ⟹ randomNullCodeCovers c z :=
    inf_le_right.trans (iInf_le _ z)
  have hCover := (le_inf hImp (le_top.trans hz)).trans bv_imp_elim
  exact le_antisymm ((le_inf inf_le_left hCover).trans (hAvoid _ hi).le) bot_le

/-- No name of a family indexed by the preserved ω₁ covers all binary reals
by valid cylinder codes in the very same model. -/
theorem randomModel_no_omegaOne_coded_cover (f : Name) :
    namedCodeCover smallOrdinal f randomNullCodeValid randomNullCodeCovers = ⊥ := by
  apply randomModel_named_small_cover_bot smallOrdinal f randomNullCodeValid randomNullCodeCovers
    randomNullCodeValid_congr randomNullCodeCovers_congr randomNullCode_fresh small_lt_coordinates
  exact uncountable_coordinates

/-- The two coded null cardinal bounds hold simultaneously, using the model's
least uncountable ordinal as the checked indexing set. -/
theorem randomModel_coded_null_gap : (⊤ : RandomAlgebra) ≤
    (checkedSmall =ᴮ bSet.aleph_one) ⊓
      (⨅ f : Name, (namedCodeCover smallOrdinal f randomNullCodeValid randomNullCodeCovers)ᶜ) ⊓
      (⨆ T : Name, (T ⊆ᴮ bSet.bv_powerset bSet.omega) ⊓ bSet.injects_into T checkedSmall ⊓
        ⨅ c : Name, (randomNullCodeValid c ⊓
          (⨅ z : Name, (z ∈ᴮ T) ⟹ randomNullCodeCovers c z))ᶜ) := by
  refine le_inf (le_inf (randomModel_aleph_one_preserved Coordinates) ?_) ?_
  · apply le_iInf
    intro f
    rw [randomModel_no_omegaOne_coded_cover f,compl_bot]
  · refine le_iSup_of_le randomSmallFamily
      (le_inf (le_inf randomSmallFamily_subset randomSmallFamily_injects_omegaOne) ?_)
    apply le_iInf
    intro c
    rw [randomSmallFamily_not_coded_null c,compl_bot]

/-- The named set is coded null when a valid code covers all its members. -/
def randomCodedNull {I : Type} (T : bSet (RandomRealProbabilityAlgebra I)) : RandomRealProbabilityAlgebra I :=
  ⨆ c : bSet (RandomRealProbabilityAlgebra I), randomNullCodeValid c ⊓
    (⨅ z : bSet (RandomRealProbabilityAlgebra I), (z ∈ᴮ T) ⟹ randomNullCodeCovers c z)

theorem randomCodedNull_ext {I : Type} : bSet.B_ext (@randomCodedNull I) := by
  unfold randomCodedNull
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iInf (h := fun _ =>
    bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const))))

private theorem randomCodedNull_fresh {I : Type} (T : bSet (RandomRealProbabilityAlgebra I)) :
    ∃ S : Set I, S.Countable ∧ ∀ j ∉ S, randomCodedNull T ⊓ (randomRealName j ∈ᴮ T) = ⊥ := by
  let C (c : bSet (RandomRealProbabilityAlgebra I)) := randomNullCodeValid c ⊓
    (⨅ z : bSet (RandomRealProbabilityAlgebra I), (z ∈ᴮ T) ⟹ randomNullCodeCovers c z)
  have hExt : bSet.B_ext C := bSet.B_ext_inf randomNullCodeValid_congr
    (bSet.B_ext_iInf (h := fun z => bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := randomNullCodeCovers_congr z)))
  obtain ⟨c,hc⟩ := bSet.exists_convert (Γ := randomCodedNull T) (ϕ := C) le_rfl hExt
  obtain ⟨S,hS,hFresh⟩ := randomNullCode_fresh c
  refine ⟨S,hS,fun j hj => ?_⟩
  let z := randomRealName j
  have hImp : randomCodedNull T ≤ (z ∈ᴮ T) ⟹ randomNullCodeCovers c z :=
    (hc.trans inf_le_right).trans (iInf_le _ z)
  have hCover := (le_inf (inf_le_left.trans hImp) inf_le_right).trans bv_imp_elim
  exact le_antisymm ((le_inf (inf_le_left.trans (hc.trans inf_le_left)) hCover).trans (hFresh j hj).le) bot_le

/-- No family of named coded-null sets indexed by ω₁ covers the model's binary reals. -/
theorem randomModel_no_omegaOne_named_null_set_cover (f : Name) :
    namedCodeCover smallOrdinal f randomCodedNull (fun T z => z ∈ᴮ T) = ⊥ :=
  randomModel_named_small_cover_bot smallOrdinal f randomCodedNull (fun T z => z ∈ᴮ T)
    randomCodedNull_ext (fun _ => bSet.B_ext_mem_right) randomCodedNull_fresh small_lt_coordinates
    uncountable_coordinates

theorem randomSmallFamily_named_not_null : randomCodedNull randomSmallFamily = ⊥ :=
  le_antisymm (iSup_le fun c => (randomSmallFamily_not_coded_null c).le) bot_le

/-- The exhibited family is forced to be uncountable. -/
theorem randomSmallFamily_not_countable : bSet.injects_into randomSmallFamily bSet.omega = (⊥ : RandomAlgebra) := by
  refine le_antisymm ?_ bot_le
  have h := randomModel_countable_coded_null randomSmallFamily le_rfl
  exact h.trans randomSmallFamily_named_not_null.le

#print axioms randomSmallFamily_subset
#print axioms randomSmallFamily_injects_omegaOne
#print axioms randomSmallFamily_not_coded_null
#print axioms randomModel_no_omegaOne_coded_cover
#print axioms randomModel_coded_null_gap
#print axioms randomModel_no_omegaOne_named_null_set_cover
#print axioms randomSmallFamily_not_countable

end
