import A4NamedBinaryNullConverse
import A4NamedCircleProductProbabilityTrainNull

/-! A zero lookup in the completed probability graph implies coded
outer-nullness, including on the pushed-forward training carrier. -/

open LeanPapers.DirectSums.Risk A4CompletedSections A4CodedNull A4RationalCovers
open MeasureTheory Lattice
open scoped bSet Flypitch Classical Cardinal

noncomputable section

namespace A4Probability

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- The completion adds no positive probability to a Borel representative's
internally coded null exceptional set. A completed zero-probability event
itself has a valid named cover. -/
theorem completedBinaryProbabilityGraph_codedNull_of_zero {I : Type} {Γ : B I} (S : Name I)
    (h : Γ ≤ bSet.pair S (measurableRationalCutName (fun _ : I → ℕ → Bool => (0 : ℝ)) measurable_const)
      ∈ᴮ completedBinaryProbabilityGraph I) : Γ ≤ randomCodedNull S := by
  obtain ⟨E,N,hN,hOff,hP⟩ := completedBinaryProbabilityGraph_represents h
  let R := namedBinarySection E.val E.property
  have hR : Γ ≤ randomCodedNull R := namedBinarySection_codedNull_of_probability_zero E (bSet.bv_symm hP)
  have hTyped := (completedBinaryProbabilityGraph_is_function I).trans inf_le_right
  have hS := bSet.mem_left_of_prod_mem (bSet.mem_of_mem_subset (le_top.trans hTyped) h)
  have hSub : Γ ≤ S ⊆ᴮ binaryCarrier I :=
    hS.trans ((completedTestFamily_mem (binaryCarrier I) (binaryBorel I) (binaryCodedNullFamily I) S).le.trans inf_le_left)
  let sets (i : ℕ) := if i = 0 then N else R
  have hNull (i : ℕ) : Γ ≤ randomCodedNull (sets i) := by
    by_cases hi : i = 0
    · simpa only [sets,hi,if_true] using hN
    · simpa only [sets,hi,if_false] using hR
  obtain ⟨c,hValid,hCovers⟩ := countable_named_union_cover sets hNull
  refine le_iSup_of_le c (le_inf hValid (le_iInf fun z => ?_))
  rw [← deduction]
  let Δ := Γ ⊓ (z ∈ᴮ S)
  let n := (z ∈ᴮ N)
  have hX : Δ ≤ z ∈ᴮ binaryCarrier I := bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right
  have hOff' : Δ ≤ nᶜ ⟹ bihimp (z ∈ᴮ S) (z ∈ᴮ R) :=
    (le_inf (inf_le_left.trans (hOff.trans (iInf_le _ z))) hX).trans bv_imp_elim
  have hr : Δ ⊓ nᶜ ≤ z ∈ᴮ R := by
    have hEq : Δ ⊓ nᶜ ≤ bihimp (z ∈ᴮ S) (z ∈ᴮ R) :=
      (le_inf (inf_le_left.trans hOff') inf_le_right).trans bv_imp_elim
    exact (le_inf le_rfl (inf_le_left.trans inf_le_right)).trans (le_bihimp_iff.mp hEq).1
  have hn : Γ ⊓ n ≤ randomNullCodeCovers c z := by
    simpa only [sets,if_pos rfl,n] using hCovers 0 z
  have hRz : Γ ⊓ (z ∈ᴮ R) ≤ randomNullCodeCovers c z := by
    simpa only [sets,show (1 : ℕ) ≠ 0 by decide,if_false] using hCovers 1 z
  change Δ ≤ _
  have he : Δ = (Δ ⊓ n) ⊔ (Δ ⊓ nᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [he]
  exact sup_le ((inf_le_inf_right _ inf_le_left).trans hn)
    ((le_inf (inf_le_left.trans inf_le_left) hr).trans hRz)

#print axioms completedBinaryProbabilityGraph_codedNull_of_zero

end A4Probability

namespace A4MarkedCircle

open A4Probability

/-- Zero probability in a typed binary pushforward graph implies membership
in the actual pushed-forward coded exceptional family. -/
theorem binaryPushforwardNullFamily_mem_of_probability_zero {I : Type} {Γ : B I} (target decoder S : Name I)
    (h : Γ ≤ bSet.pair S (measurableRationalCutName (fun _ : I → ℕ → Bool => (0 : ℝ)) measurable_const)
      ∈ᴮ binaryPushforwardCompletedProbabilityGraph target decoder) :
    Γ ≤ S ∈ᴮ binaryPushforwardNullFamily target decoder := by
  have hh := h.trans (binaryPushforwardCompletedProbabilityGraph_pair target decoder S _).le
  have hSub := ((bSet.mem_left_of_prod_mem (hh.trans inf_le_left)).trans
    (binaryPushforwardCompletedFamily_mem target decoder S).le).trans inf_le_left
  rw [binaryPushforwardNullFamily_mem]
  exact le_inf hSub (completedBinaryProbabilityGraph_codedNull_of_zero _ (hh.trans inf_le_right))

private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev Index := smallLebesgueCutFamily.type

/-- The exceptional translated-prefix event at any training coordinate
belongs to the exact null family supplied to the product-risk formula. -/
theorem translatedPrefixHitTrainCell_mem_nullFamily {r n : ℕ} (i : Fin r) (k : Fin n)
    (j : Index) (shift : Name Coordinates) {Γ : B Coordinates}
    (hShift : Γ ≤ shift ∈ᴮ circleParamSpace Coordinates) :
    Γ ≤ markedCircleProductTrainCellEvent i k (translatedPrefixHitEvent j shift) ∈ᴮ
      markedCircleProductTrainNullFamily Coordinates r n :=
  binaryPushforwardNullFamily_mem_of_probability_zero _ _ _
    (translatedPrefixHitTrainCell_probability_zero i k j shift hShift)

#print axioms binaryPushforwardNullFamily_mem_of_probability_zero
#print axioms translatedPrefixHitTrainCell_mem_nullFamily

end A4MarkedCircle
