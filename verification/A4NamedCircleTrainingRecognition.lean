import A4NamedCircleRecognition
import A4NamedCircleObservations
import A4NamedCircleTupleReadings

/-! Connect the shared-prefix signal to the actual training observation graph. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4RationalCovers
open LeanPapers.DirectSums.Risk.MeasurableEventGerm MeasureTheory Set
open scoped bSet Flypitch

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

def NamedCircleRecord.inputName {I : Type} (x : NamedCircleRecord I) : Name I := bSet.pair x.inputTag x.inputPoint
def NamedCircleRecord.outputName {I : Type} (x : NamedCircleRecord I) : Name I := bSet.pair x.outputTag x.outputPoint

/-- Typed input and label tuples have simultaneous representations by their
actual record components, under the same model condition. -/
theorem exists_namedCircleRecords {I : Type} (n : ℕ) (s a : Name I) {Γ : B I}
    (hs : Γ ≤ s ∈ᴮ circleTupleCarrier (markedCircleInputCarrier I) n)
    (ha : Γ ≤ a ∈ᴮ circleTupleCarrier (markedCircleLabelCarrier I) n) :
    ∃ d : NamedCircleRecords I n,
      (Γ ≤ s =ᴮ circleTupleName n (fun i => (d i).inputName)) ∧
      (Γ ≤ a =ᴮ circleTupleName n (fun i => (d i).outputName)) ∧
      ∀ i, (Γ ≤ (d i).inputPoint ∈ᴮ circleParamSpace I) ∧
        (Γ ≤ (d i).outputPoint ∈ᴮ circleParamSpace I) := by
  obtain ⟨f,hF,hf⟩ := circleTupleName_exists _ n s hs
  obtain ⟨g,hG,hg⟩ := circleTupleName_exists _ n a ha
  have split (i : Fin n) : ∃ d : NamedCircleRecord I,
      (Γ ≤ f i =ᴮ d.inputName) ∧ (Γ ≤ g i =ᴮ d.outputName) ∧
      (Γ ≤ d.inputPoint ∈ᴮ circleParamSpace I) ∧ (Γ ≤ d.outputPoint ∈ᴮ circleParamSpace I) := by
    obtain ⟨xt,_,xp,hxp,hx⟩ := bSet.mem_prod_iff₂.mp (hf i)
    obtain ⟨yt,_,yp,hyp,hy⟩ := bSet.mem_prod_iff₂.mp (hg i)
    exact ⟨⟨xt,xp,yt,yp⟩,hx,hy,hxp,hyp⟩
  choose d hD using split
  exact ⟨d,bSet.bv_trans hF (circleTupleName_congr n _ _ (fun i => (hD i).1)),
    bSet.bv_trans hG (circleTupleName_congr n _ _ (fun i => (hD i).2.1)),fun i => (hD i).2.2⟩

private theorem circleRecordLabel_known {I : Type} (T : Name I) (x : NamedCircleRecord I)
    (c : Bool) (p : Name I) (j : Fin 3) (hj : j = 1 ∨ j = 2) {Γ : B I}
    (hT : Γ ≤ circleTargetName c p ∈ᴮ markedCircleTargetCarrier T)
    (hp : Γ ≤ p ∈ᴮ circleParamSpace I) (hx : Γ ≤ x.inputPoint ∈ᴮ circleParamSpace I)
    (hTag : Γ ≤ x.inputTag =ᴮ bSet.of_nat j.val)
    (hGraph : Γ ≤ bSet.pair (bSet.pair (circleTargetName c p) (bSet.pair ∅ x.inputName)) x.outputName ∈ᴮ
      markedCircleLabelGraph T (circleTupleCarrier (markedCircleInputCarrier I) 0)) :
    let k : Fin 2 := if c then 0 else 1
    (Γ ≤ x.outputTag =ᴮ bSet.of_nat (labelTag k j).val) ∧
    Γ ≤ x.outputPoint =ᴮ (if j = 1 ∨ c = true then p else circleAddName x.inputPoint p) := by
  let k : Fin 2 := if c then 0 else 1
  let S := circleTupleCarrier (markedCircleInputCarrier I) 0
  obtain ⟨f,hf,hP⟩ := exists_circleParamReading hp
  obtain ⟨g,hg,hX⟩ := exists_circleParamReading hx
  have hSym : Γ ≤ circleTargetName c p =ᴮ tagged k.val (namedCircleParam f hf) := by
    cases c <;> exact bSet.pair_congr bSet.bv_refl hP
  have hIn : Γ ≤ x.inputName =ᴮ tagged j.val (namedCircleParam g hg) := bSet.pair_congr hTag hX
  have hOut := markedCircleLabelGraph_entry T S ∅ k j f g hf hg (bSet.mem_congr hSym bSet.bv_refl hT)
    (bSet.mem_singleton_of_eq bSet.bv_refl)
  have hEq := bSet.eq_of_is_func_of_eq (le_top.trans (markedCircleLabelGraph_is_func T S))
    (bSet.pair_congr hSym (bSet.pair_congr bSet.bv_refl hIn)) hGraph hOut
  have hPair := bSet.pair_eq_pair_iff.mp hEq
  refine ⟨hPair.1,bSet.bv_trans hPair.2 ?_⟩
  let P := fun ω => labelPoint k j (f ω) (g ω)
  have hPm := labelPoint_measurable k j f g hf hg
  have forceEq (Q : _) (hQ : Measurable Q) (h : ∀ ω, P ω = Q ω) :
      (⊤ : B I) ≤ namedCircleParam P hPm =ᴮ namedCircleParam Q hQ := by
    rw [← ofSet_univ]
    exact namedCircleParam_congr _ _ _ _ MeasurableSet.univ (ae_of_all _ fun ω _ => h ω)
  rcases hj with he | he
  · subst j
    have hF := forceEq f hf (fun _ => by simp [P,labelPoint])
    exact bSet.bv_trans (le_top.trans hF) (bSet.bv_symm hP)
  · subst j
    cases c with
    | true =>
      have hF := forceEq f hf (fun _ => by simp [P,k,labelPoint])
      exact bSet.bv_trans (le_top.trans hF) (bSet.bv_symm hP)
    | false =>
      have hF := forceEq (fun ω => g ω+f ω) (hg.add hf) (fun _ => by simp [P,k,labelPoint])
      exact bSet.bv_trans (le_top.trans hF) (bSet.bv_symm (circleAddName_exact _ _ g f hg hf hX hP))

/-- The actual observation tuple supplies the label identities used by
marker recognition and by comparison of two distinct ordinary samples. -/
theorem namedRecordsFit_of_observation {I : Type} (T : Name I) (n : ℕ) (d : NamedCircleRecords I n)
    (c : Bool) (p test : Name I) {Γ : B I}
    (hT : Γ ≤ circleTargetName c p ∈ᴮ markedCircleTargetCarrier T)
    (hp : Γ ≤ p ∈ᴮ circleParamSpace I)
    (hx : ∀ i, Γ ≤ (d i).inputPoint ∈ᴮ circleParamSpace I)
    (hObs : Γ ≤ bSet.pair (bSet.pair (circleTargetName c p)
      (bSet.pair (circleTupleName n (fun i => (d i).inputName)) test))
      (circleTupleName n (fun i => (d i).outputName)) ∈ᴮ markedCircleObservationGraph T n) :
    NamedRecordsFit d c p Γ := by
  have hLabel := markedCircleObservationGraph_components T n _ test _ _ hObs
  have hMark (i : Fin n) := circleRecordLabel_known T (d i) c p 1 (Or.inl rfl)
    (inf_le_left.trans hT) (inf_le_left.trans hp) (inf_le_left.trans (hx i)) inf_le_right (inf_le_left.trans (hLabel i))
  have hOrd (i : Fin n) := circleRecordLabel_known T (d i) c p 2 (Or.inr rfl)
    (inf_le_left.trans hT) (inf_le_left.trans hp) (inf_le_left.trans (hx i)) inf_le_right (inf_le_left.trans (hLabel i))
  refine ⟨hp,hx,?_,?_,?_⟩
  · intro i
    cases c <;> exact (hMark i).1
  · exact fun i => (hMark i).2
  · intro i
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simpa only [h21,false_or] using (hOrd i).2

#print axioms exists_namedCircleRecords
#print axioms namedRecordsFit_of_observation

end A4MarkedCircle
