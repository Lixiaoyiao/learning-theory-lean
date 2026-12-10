import A4NamedRationalCoverGraphs
import A4ArbitraryRationalCover

/-! The null-cover cardinal bounds on the model's actual rational Dedekind cuts. -/

open LeanPapers.DirectSums.Risk Lattice Set
open scoped bSet Flypitch Cardinal

noncomputable section

namespace A4RationalCovers

private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := bSet (Algebra I)

theorem cut_ext {I : Type} : bSet.B_ext (@rationalDedekindCutValue I) := by
  unfold rationalDedekindCutValue
  refine bSet.B_ext_inf (bSet.B_ext_inf (bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_subset_left ?_) ?_) ?_) ?_
  · exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_right)
  · exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const
      (bSet.B_ext_neg (h := bSet.B_ext_mem_right)))
  · exact bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_iInf (h := fun _ =>
      bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_imp
        (h₁ := bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_right) (h₂ := bSet.B_ext_mem_right)))))
  · exact bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
      (h₂ := bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_iSup (h := fun _ =>
        bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_right)))))

/-- The set of subsets of the checked rational carrier satisfying the rounded
lower-cut axioms. -/
def dedekindCutSpace (I : Type) : Name I :=
  let u := bSet.bv_powerset (rationalNameCarrier I)
  bSet.subset.mk (u := u) (fun i => rationalDedekindCutValue (u.func i))

theorem randomLebesgueCutName_mem_space {I : Type} (i : I) :
    (⊤ : Algebra I) ≤ randomLebesgueCutName i ∈ᴮ dedekindCutSpace I := by
  let c := randomLebesgueCutName i
  let u := bSet.bv_powerset (rationalNameCarrier I)
  have hCut : (⊤ : Algebra I) ≤ rationalDedekindCutValue c := (randomLebesgueCutName_isDedekind i).ge
  have hc : (⊤ : Algebra I) ≤ c ∈ᴮ u := bSet.bv_powerset_spec.mp
    (hCut.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))))
  have h : (⊤ : Algebra I) ≤ (c ∈ᴮ u) ⊓ rationalDedekindCutValue c := le_inf hc hCut
  refine h.trans ?_
  apply (bSet.mem_subset.mk_iff (x := u)).mpr
  rw [bSet.mem_unfold, iSup_inf_eq']
  apply iSup_le
  intro j
  apply le_iSup_of_le j
  refine le_inf (inf_le_left.trans inf_le_right) (le_inf ?_ (inf_le_left.trans inf_le_left))
  exact (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans (cut_ext c (u.func j))

private abbrev smallOrdinal := PSet.card_ex (Cardinal.aleph 1)
private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev R := Algebra Coordinates
private abbrev RealName := Name Coordinates
private abbrev checkedSmall : RealName := bSet.check smallOrdinal

private theorem card_small : #smallOrdinal.Type = Cardinal.aleph 1 :=
  PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 1)

private theorem card_coordinates : #Coordinates = Cardinal.aleph 2 :=
  PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 2)

private def smallCoordinateEmbedding : smallOrdinal.Type ↪ Coordinates :=
  Classical.choice ((Cardinal.le_def _ _).mp (by
    rw [card_small,card_coordinates]
    exact PSet.aleph_one_lt_aleph_two.le))

private def smallCoordinate (i : checkedSmall.type) : Coordinates := smallCoordinateEmbedding (bSet.check_cast i)

private theorem checkCast_injective : Function.Injective (@bSet.check_cast R _ smallOrdinal) := by
  intro i j h
  have he := congrArg (@bSet.check_cast_symm R _ smallOrdinal) h
  simpa [bSet.check_cast_symm,bSet.check_cast] using he

private theorem smallCoordinate_injective : Function.Injective smallCoordinate :=
  smallCoordinateEmbedding.injective.comp checkCast_injective

/-- The named set of Dedekind reals at a ground subfamily of `ω₁` coordinates. -/
def smallLebesgueCutFamily : RealName := bSet.check'' (fun i => randomLebesgueCutName (smallCoordinate i))

theorem smallLebesgueCutFamily_func_ne {i j : smallLebesgueCutFamily.type} (h : i ≠ j) :
    (smallLebesgueCutFamily.func i =ᴮ smallLebesgueCutFamily.func j) = ⊥ :=
  randomLebesgueCutName_distinct (fun he => h (smallCoordinate_injective he))

theorem smallLebesgueCutFamily_subset :
    (⊤ : R) ≤ smallLebesgueCutFamily ⊆ᴮ dedekindCutSpace Coordinates := by
  rw [bSet.subset_unfold]
  apply le_iInf
  intro i
  rw [← deduction]
  exact le_top.trans (randomLebesgueCutName_mem_space (smallCoordinate i))

theorem smallLebesgueCutFamily_injects_omegaOne :
    (⊤ : R) ≤ bSet.injects_into smallLebesgueCutFamily checkedSmall := by
  let F : smallLebesgueCutFamily.type → checkedSmall.type := id
  let enable : smallLebesgueCutFamily.type → R := fun _ => ⊤
  have hExt (i j : smallLebesgueCutFamily.type) {Γ : R}
      (h : Γ ≤ smallLebesgueCutFamily.func i =ᴮ smallLebesgueCutFamily.func j) :
      Γ ≤ checkedSmall.func (F i) =ᴮ checkedSmall.func (F j) := by
    by_cases hij : i = j
    · subst j
      exact le_top.trans bSet.bv_refl
    · exact (h.trans (smallLebesgueCutFamily_func_ne hij).le).trans bot_le
  have hMem (i : smallLebesgueCutFamily.type) {Γ : R} (_ : Γ ≤ smallLebesgueCutFamily.bval i) :
      Γ ≤ checkedSmall.bval (F i) ∧ Γ ≤ enable i := by
    change Γ ≤ (bSet.check smallOrdinal : RealName).bval (F i) ∧ Γ ≤ ⊤
    rw [bSet.check_bval_top]
    exact ⟨le_top,le_top⟩
  have hInj (i j : smallLebesgueCutFamily.type) {Γ : R}
      (h : Γ ≤ checkedSmall.func (F i) =ᴮ checkedSmall.func (F j)) :
      Γ ≤ smallLebesgueCutFamily.func i =ᴮ smallLebesgueCutFamily.func j := by
    by_cases hij : i = j
    · subst j
      exact le_top.trans bSet.bv_refl
    have he : bSet.check_cast (F i) ≠ bSet.check_cast (F j) := fun he => hij (checkCast_injective he)
    change Γ ≤ (bSet.check smallOrdinal : RealName).func (F i) =ᴮ (bSet.check smallOrdinal : RealName).func (F j) at h
    rw [bSet.check_func,bSet.check_func] at h
    have hNe : ¬ PSet.Equiv (smallOrdinal.Func (bSet.check_cast (F i)))
        (smallOrdinal.Func (bSet.check_cast (F j))) := PSet.ordinalMk_inj _ _ _ he
    rw [bSet.check_bv_eq_bot_of_not_equiv hNe] at h
    exact h.trans bot_le
  exact le_iSup_of_le (bSet.functionMk' F enable hExt hMem)
    (le_inf (bSet.is_func'_of_is_function (bSet.functionMk'_is_function F enable hExt hMem))
      (bSet.functionMk'_is_inj F enable hExt hMem hInj))

/-- An indexed entry of the actual small family is a coordinate outside
any given countable support. -/
theorem smallLebesgueCutFamily_has_fresh_entry (S : Set Coordinates) (hS : S.Countable) :
    ∃ i : smallLebesgueCutFamily.type, ∃ j ∉ S, smallLebesgueCutFamily.func i = randomLebesgueCutName j := by
  have hOutside : ∃ i : checkedSmall.type, smallCoordinate i ∉ S := by
    by_contra! hAll
    haveI : Countable S := hS.to_subtype
    let g : checkedSmall.type ↪ S :=
      ⟨fun i => ⟨smallCoordinate i,hAll i⟩, by
        intro i j h
        exact smallCoordinate_injective (congrArg Subtype.val h)⟩
    haveI : Countable checkedSmall.type := g.countable
    have hle : #((bSet.check smallOrdinal : RealName).type) ≤ ℵ₀ := Cardinal.mk_le_aleph0
    rw [bSet.check_type',card_small] at hle
    exact Cardinal.aleph0_lt_aleph_one.not_ge hle
  obtain ⟨i,hi⟩ := hOutside
  exact ⟨i,smallCoordinate i,hi,rfl⟩

/-- The actual small family contains an independent coordinate outside any
given countable support. -/
theorem smallLebesgueCutFamily_has_fresh (S : Set Coordinates) (hS : S.Countable) :
    ∃ j ∉ S, (⊤ : R) ≤ randomLebesgueCutName j ∈ᴮ smallLebesgueCutFamily := by
  obtain ⟨i,j,hj,hi⟩ := smallLebesgueCutFamily_has_fresh_entry S hS
  refine ⟨j,hj,?_⟩
  rw [← hi]
  exact bSet.mem_mk'' (x := smallLebesgueCutFamily) (a := i) le_rfl

theorem smallLebesgueCutFamily_not_covered (f : RealName)
    (hFresh : ∃ S : Set Coordinates, S.Countable ∧ ∀ j ∉ S,
      rationalCoverGraphValid f ⊓ rationalCoverGraphCovers f (randomLebesgueCutName j) = ⊥) :
    rationalCoverGraphValid f ⊓
      (⨅ z : RealName, (z ∈ᴮ smallLebesgueCutFamily) ⟹ rationalCoverGraphCovers f z) = ⊥ := by
  obtain ⟨S,hS,hAvoid⟩ := hFresh
  obtain ⟨j,hj,hz⟩ := smallLebesgueCutFamily_has_fresh S hS
  let z := randomLebesgueCutName j
  let Γ := rationalCoverGraphValid f ⊓ (⨅ y : RealName, (y ∈ᴮ smallLebesgueCutFamily) ⟹ rationalCoverGraphCovers f y)
  have hImp : Γ ≤ (z ∈ᴮ smallLebesgueCutFamily) ⟹ rationalCoverGraphCovers f z := inf_le_right.trans (iInf_le _ z)
  have hCover := (le_inf hImp (le_top.trans hz)).trans bv_imp_elim
  exact le_antisymm ((le_inf inf_le_left hCover).trans (hAvoid j hj).le) bot_le

/-- For interval codes that meet the fresh-coordinate criterion, no named
function indexed by the preserved `ω₁` covers the Dedekind-cut space. -/
theorem randomModel_no_omegaOne_rational_interval_cover (f : RealName)
    (hFresh : ∀ c : RealName, ∃ S : Set Coordinates, S.Countable ∧ ∀ j ∉ S,
      rationalCoverGraphValid c ⊓ rationalCoverGraphCovers c (randomLebesgueCutName j) = ⊥) :
    namedCodeCover smallOrdinal f rationalCoverGraphValid rationalCoverGraphCovers (dedekindCutSpace Coordinates) = ⊥ := by
  apply randomModel_named_small_coverOn_bot smallOrdinal f (dedekindCutSpace Coordinates)
    randomLebesgueCutName randomLebesgueCutName_mem_space rationalCoverGraphValid rationalCoverGraphCovers
    rationalCoverGraphValid_ext rationalCoverGraphCovers_ext hFresh
  · rw [card_small,card_coordinates]
    exact PSet.aleph_one_lt_aleph_two
  · rw [card_coordinates]
    exact Cardinal.aleph0_lt_aleph_one.trans PSet.aleph_one_lt_aleph_two

theorem rationalCoverGraph_fresh {I : Type} (f : Name I) :
    ∃ S : Set I, S.Countable ∧ ∀ j ∉ S,
      rationalCoverGraphValid f ⊓ rationalCoverGraphCovers f (randomLebesgueCutName j) = ⊥ := by
  let Γ := rationalCoverGraphValid f
  obtain ⟨a,b,hRat,hBudget,hCovers⟩ := rationalCoverGraph_select f
  obtain ⟨S,hCount,hMiss⟩ := rationalCover_fresh_under_condition Γ a b
    (fun k n => (hRat k n).trans inf_le_left) (fun k n => (hRat k n).trans inf_le_right) hBudget
  refine ⟨S,hCount,fun j hj => le_antisymm ?_ bot_le⟩
  exact (le_inf inf_le_left (hCovers (randomLebesgueCutName j))).trans (hMiss j hj).le

/-- In the model, a family of rational interval cover graphs indexed by `ω₁`
cannot cover all Dedekind reals, while an `ω₁`-sized set of Dedekind reals
cannot be covered by any one such graph. -/
theorem randomModel_rational_interval_null_gap : (⊤ : R) ≤
    (checkedSmall =ᴮ bSet.aleph_one) ⊓
    (⨅ f : RealName, (namedCodeCover smallOrdinal f rationalCoverGraphValid rationalCoverGraphCovers
      (dedekindCutSpace Coordinates))ᶜ) ⊓
    (⨆ T : RealName, (T ⊆ᴮ dedekindCutSpace Coordinates) ⊓ bSet.injects_into T checkedSmall ⊓
      ⨅ c : RealName, (rationalCoverGraphValid c ⊓ (⨅ z : RealName, (z ∈ᴮ T) ⟹ rationalCoverGraphCovers c z))ᶜ) := by
  refine le_inf (le_inf (randomModel_aleph_one_preserved Coordinates) ?_) ?_
  · apply le_iInf
    intro f
    rw [randomModel_no_omegaOne_rational_interval_cover f (fun c => rationalCoverGraph_fresh c),compl_bot]
  · refine le_iSup_of_le smallLebesgueCutFamily
      (le_inf (le_inf smallLebesgueCutFamily_subset smallLebesgueCutFamily_injects_omegaOne) ?_)
    apply le_iInf
    intro c
    rw [smallLebesgueCutFamily_not_covered c (rationalCoverGraph_fresh c),compl_bot]

#print axioms randomLebesgueCutName_mem_space
#print axioms smallLebesgueCutFamily_injects_omegaOne
#print axioms smallLebesgueCutFamily_not_covered
#print axioms randomModel_no_omegaOne_rational_interval_cover
#print axioms randomModel_rational_interval_null_gap

end A4RationalCovers
