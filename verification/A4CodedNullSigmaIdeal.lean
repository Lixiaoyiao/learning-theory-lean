import A4FamilyGapModels
import LeanPapers.DirectSums.Risk.CountableBinaryNullCovers

/-! Closure of the coded null ideal for actual internal countable families. -/

open LeanPapers.DirectSums.Risk Set Lattice MeasureTheory MeasurableEventGerm
open scoped bSet Flypitch

noncomputable section

namespace A4CodedNull

private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := bSet (Algebra I)
private abbrev RealNames (I : Type) : Name I := bSet.bv_powerset bSet.omega

private def containsValue {I : Type} (code T : Name I) : Algebra I :=
  ⨅ z : Name I, (z ∈ᴮ T) ⟹ randomNullCodeCovers code z

theorem randomCodedNull_mono {I : Type} {Γ : Algebra I} {S T : Name I}
    (hSub : Γ ≤ S ⊆ᴮ T) (hNull : Γ ≤ randomCodedNull T) : Γ ≤ randomCodedNull S := by
  let P (c : Name I) := randomNullCodeValid c ⊓ containsValue c T
  have hExt : bSet.B_ext P := bSet.B_ext_inf randomNullCodeValid_congr
    (bSet.B_ext_iInf (h := fun z => bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := randomNullCodeCovers_congr z)))
  obtain ⟨c,hc⟩ := bSet.exists_convert (ϕ := P) hNull hExt
  refine le_iSup_of_le c (le_inf (hc.trans inf_le_left) (le_iInf fun z => ?_))
  rw [← deduction]
  have hz : Γ ⊓ (z ∈ᴮ S) ≤ z ∈ᴮ T := bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right
  exact (le_inf (inf_le_left.trans ((hc.trans inf_le_right).trans (iInf_le _ z))) hz).trans bv_imp_elim

/-- The union code is a name whose validity has Boolean value one. Its
coverage includes the guarded coverage of each of the input names. -/
theorem exists_joinedCode {I : Type} (codes : ℕ → Name I) :
    ∃ c : Name I, (⊤ : Algebra I) ≤ randomNullCodeValid c ∧
      ∀ i (z : Name I), randomNullCodeValid (codes i) ⊓ randomNullCodeCovers (codes i) z ≤
        randomNullCodeCovers c z := by
  choose val hVal hRead using fun i => exists_reading_of_name (codes i)
  let join (ω : I → ℕ → Bool) := countableBinaryNullCover (fun i => val i ω)
  have hJoin : Measurable join := measurable_countableBinaryNullCover.comp (measurable_pi_iff.mpr hVal)
  let c := measurableBinaryName join hJoin
  have hc := measurableBinaryName_reads join hJoin
  refine ⟨c,?_,fun i z => ?_⟩
  · have hV := ofSet_binaryCoverValidValue join hJoin hc
    have he : join ⁻¹' {v | BinaryCoverValid v} = univ := eq_univ_of_forall fun _ => countableBinaryNullCover_valid _
    exact (ofSet_univ.symm.trans ((ofSet_congr he _ MeasurableSet.univ).symm.trans hV)).le
  · obtain ⟨real,hReal,hZ⟩ := exists_reading_of_name z
    have hIn := ofSet_binaryNullCoverValues (val i) real (hVal i) hReal (hRead i) hZ
    have hOut := ofSet_binaryCoveredValue join real hJoin hReal hc hZ
    unfold randomNullCodeValid randomNullCodeCovers
    dsimp only [c]
    rw [← hIn,← hOut]
    apply (ofSet_le_iff _ _).mpr
    exact ae_of_all _ (fun ω h => binaryCoveredSet_subset_countableBinaryNullCover (fun j => val j ω) i h.1 h.2)

/-- Under a single Boolean condition, the union over any actual sequence of
names is coded null if each of its entries is coded null. The cover is uniform
over all real names. -/
theorem countable_named_union_cover {I : Type} {Γ : Algebra I} (sets : ℕ → Name I)
    (hNull : ∀ i, Γ ≤ randomCodedNull (sets i)) :
    ∃ c : Name I, Γ ≤ randomNullCodeValid c ∧
      ∀ i (z : Name I), Γ ⊓ (z ∈ᴮ sets i) ≤ randomNullCodeCovers c z := by
  let good (i : ℕ) (c : Name I) := randomNullCodeValid c ⊓ containsValue c (sets i)
  have hExt (i : ℕ) : bSet.B_ext (good i) := bSet.B_ext_inf randomNullCodeValid_congr
    (bSet.B_ext_iInf (h := fun z => bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := randomNullCodeCovers_congr z)))
  choose codes hCodes using fun i => bSet.exists_convert (ϕ := good i) (hNull i) (hExt i)
  obtain ⟨c,hValid,hJoin⟩ := exists_joinedCode codes
  refine ⟨c,le_top.trans hValid,fun i z => ?_⟩
  have hv : Γ ⊓ (z ∈ᴮ sets i) ≤ randomNullCodeValid (codes i) := inf_le_left.trans ((hCodes i).trans inf_le_left)
  have hp : Γ ⊓ (z ∈ᴮ sets i) ≤ (z ∈ᴮ sets i) ⟹ randomNullCodeCovers (codes i) z :=
    inf_le_left.trans (((hCodes i).trans inf_le_right).trans (iInf_le _ z))
  exact (le_inf hv ((le_inf hp inf_le_right).trans bv_imp_elim)).trans (hJoin i z)

/-- A graph indexed by the model's natural numbers whose values are coded
null sets of binary reals. -/
def codedNullSequenceValue {I : Type} (f : Name I) : Algebra I :=
  bSet.is_func f ⊓ ⨅ n : Name I, (n ∈ᴮ bSet.omega) ⟹
    ⨆ S : Name I, (S ∈ᴮ bSet.bv_powerset (RealNames I)) ⊓ (bSet.pair n S ∈ᴮ f) ⊓ randomCodedNull S

/-- Under any condition on which a named function is a sequence of coded-null
sets, the actual internal union of its image has a null code. -/
theorem randomCodedNull_internal_union {I : Type} {Γ : Algebra I} (f : Name I)
    (h : Γ ≤ codedNullSequenceValue f) :
    Γ ≤ randomCodedNull (bSet.bv_union (bSet.image bSet.omega (bSet.bv_powerset (RealNames I)) f)) := by
  let bound := bSet.bv_powerset (RealNames I)
  let image := bSet.image bSet.omega bound f
  let P (n S : Name I) := (S ∈ᴮ bound) ⊓ (bSet.pair n S ∈ᴮ f) ⊓ randomCodedNull S
  have hFunc : Γ ≤ bSet.is_func f := h.trans inf_le_left
  have hSelect (n : ℕ) : ∃ S : Name I, Γ ≤ P (bSet.of_nat n) S := by
    have ht : Γ ≤ (bSet.of_nat n ∈ᴮ bSet.omega) ⟹ ⨆ S : Name I, P (bSet.of_nat n) S :=
      (h.trans inf_le_right).trans (iInf_le _ (bSet.of_nat n))
    have hP : bSet.B_ext (P (bSet.of_nat n)) := bSet.B_ext_inf
      (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right) randomCodedNull_ext
    exact bSet.exists_convert ((le_inf ht bSet.of_nat_mem_omega).trans bv_imp_elim) hP
  choose S hS using hSelect
  obtain ⟨c,hValid,hCover⟩ := countable_named_union_cover S (fun n => (hS n).trans inf_le_right)
  refine le_iSup_of_le c (le_inf hValid (le_iInf fun z => ?_))
  rw [← deduction]
  let Δ := Γ ⊓ (z ∈ᴮ bSet.bv_union image)
  have hIn : Δ ≤ ⨆ T : Name I, (T ∈ᴮ image) ⊓ (z ∈ᴮ T) := bSet.mem_bv_union_iff.mp inf_le_right
  refine (le_inf le_rfl hIn).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro T
  let Θ := Δ ⊓ ((T ∈ᴮ image) ⊓ (z ∈ᴮ T))
  have hIdx : Θ ≤ ⨆ i : Name I, (i ∈ᴮ bSet.omega) ⊓ (bSet.pair i T ∈ᴮ f) :=
    (bSet.mem_image_iff.mp (inf_le_right.trans inf_le_left)).2
  rw [← bSet.bounded_exists (v := bSet.omega) (ϕ := fun i => bSet.pair i T ∈ᴮ f)
    (h_congr := bSet.B_ext_pair_mem_left)] at hIdx
  simp only [bSet.omega_bval,bSet.omega_func,top_inf_eq] at hIdx
  refine (le_inf le_rfl hIdx).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro n
  let Ω := Θ ⊓ (bSet.pair (bSet.of_nat n.down) T ∈ᴮ f)
  have hΓ : Ω ≤ Γ := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hSame : Ω ≤ T =ᴮ S n.down :=
    bSet.eq_of_is_func_of_eq (hΓ.trans hFunc) bSet.bv_refl inf_le_right
      (hΓ.trans ((hS n.down).trans (inf_le_left.trans inf_le_right)))
  have hz : Ω ≤ z ∈ᴮ S n.down :=
    bSet.mem_congr bSet.bv_refl hSame (inf_le_left.trans (inf_le_right.trans inf_le_right))
  exact (le_inf hΓ hz).trans (hCover n.down z)

end A4CodedNull

#print axioms A4CodedNull.randomCodedNull_mono
#print axioms A4CodedNull.exists_joinedCode
#print axioms A4CodedNull.countable_named_union_cover
#print axioms A4CodedNull.randomCodedNull_internal_union
