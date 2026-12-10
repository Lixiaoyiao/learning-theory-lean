import A4RiskGridCellTransport
import A4RiskDecisionSuccessTransport

/-! Completed training events and their probability lookups under a
change of record representation. -/

open Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4SectionRisk

open private ctxInf ctxIInf ctxISup ctxImp from A4CHRiskEnumeration
open private mem_eq_on from A4RiskGridCellTransport

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Each typed record has a matching name, even on a mixed condition. -/
structure TrainingRowLink (G : B) (S T : bSet B) where
  related : bSet B → bSet B → B
  forth : ∀ (D : B) (s : bSet B), D ≤ G → D ≤ s ∈ᴮ S →
    ∃ t : bSet B, (D ≤ t ∈ᴮ T) ∧ D ≤ related s t
  back : ∀ (D : B) (t : bSet B), D ≤ G → D ≤ t ∈ᴮ T →
    ∃ s : bSet B, (D ≤ s ∈ᴮ S) ∧ D ≤ related s t

def TrainingRowLink.symm {G : B} {S T : bSet B} (R : TrainingRowLink G S T) : TrainingRowLink G T S :=
  ⟨fun t s => R.related s t,R.back,R.forth⟩

def TrainingRowLink.agrees {G : B} {S T : bSet B} (R : TrainingRowLink G S T)
    (D : B) (a b : bSet B → B) : Prop :=
  ∀ s t : bSet B, (D ⊓ ((s ∈ᴮ S) ⊓ (t ∈ᴮ T))) ⊓ R.related s t ≤ biimp (a s) (b t)

def trainingEventValue (S E : bSet B) (f : bSet B → B) : B :=
  ⨅ s : bSet B, biimp (s ∈ᴮ E) ((s ∈ᴮ S) ⊓ f s)

private theorem agrees_on_apply {G D V : B} {S T : bSet B} (R : TrainingRowLink G S T)
    {a b : bSet B → B} (ha : R.agrees D a b) {s t : bSet B}
    (hVD : V ≤ D) (hs : V ≤ s ∈ᴮ S) (ht : V ≤ t ∈ᴮ T) (hr : V ≤ R.related s t) :
    V ≤ biimp (a s) (b t) :=
  (le_inf (le_inf hVD (le_inf hs ht)) hr).trans (ha s t)

theorem trainingEventValue_of_correspondence {G D : B} {S T E F : bSet B}
    (R : TrainingRowLink G S T) (hDG : D ≤ G)
    (hF : D ≤ F ⊆ᴮ T)
    {a b : bSet B → B} (hPredicate : R.agrees D a b)
    (hEvent : R.agrees D (fun s => s ∈ᴮ E) (fun t => t ∈ᴮ F))
    (hE : D ≤ trainingEventValue S E a) :
    D ≤ trainingEventValue T F b := by
  apply le_iInf
  intro t
  apply le_inf
  · rw [← _root_.deduction]
    let C := D ⊓ (t ∈ᴮ F)
    have ht : C ≤ t ∈ᴮ T := bSet.mem_of_mem_subset (inf_le_left.trans hF) inf_le_right
    obtain ⟨s,hs,hr⟩ := R.back C t (inf_le_left.trans hDG) ht
    have hEvent' := agrees_on_apply R hEvent inf_le_left hs ht hr
    have ha : C ≤ a s := ((le_inf (inf_le_left.trans ((hE.trans (iInf_le _ s)).trans biimp_mp))
      ((le_inf (hEvent'.trans biimp_mpr) inf_le_right).trans bv_imp_elim)).trans bv_imp_elim).trans inf_le_right
    exact le_inf ht ((le_inf ((agrees_on_apply R hPredicate inf_le_left hs ht hr).trans biimp_mp) ha).trans bv_imp_elim)
  · rw [← _root_.deduction]
    let C := D ⊓ ((t ∈ᴮ T) ⊓ b t)
    have ht : C ≤ t ∈ᴮ T := inf_le_right.trans inf_le_left
    obtain ⟨s,hs,hr⟩ := R.back C t (inf_le_left.trans hDG) ht
    have ha : C ≤ a s := (le_inf ((agrees_on_apply R hPredicate inf_le_left hs ht hr).trans biimp_mpr)
      (inf_le_right.trans inf_le_right)).trans bv_imp_elim
    have he := (le_inf (inf_le_left.trans ((hE.trans (iInf_le _ s)).trans biimp_mpr)) (le_inf hs ha)).trans bv_imp_elim
    exact (le_inf ((agrees_on_apply R hEvent inf_le_left hs ht hr).trans biimp_mp) he).trans bv_imp_elim

/-- Transport a completed training event and all of its legitimate
probability lookups, including when the event is null. -/
structure TrainingEventsForward {G : B} (a b : ModelRiskCutNames B)
    (R : TrainingRowLink G a.training b.training) : Prop where
  move : ∀ (D : B) (E : bSet B), D ≤ G → D ≤ E ∈ᴮ a.trainComplete →
    ∃ F : bSet B, (D ≤ F ∈ᴮ b.trainComplete) ∧ (D ≤ F ⊆ᴮ b.training) ∧
      R.agrees D (fun s => s ∈ᴮ E) (fun s => s ∈ᴮ F) ∧
      (∀ p : bSet B, D ⊓ (bSet.pair E p ∈ᴮ a.trainMeasure) ≤ bSet.pair F p ∈ᴮ b.trainMeasure) ∧
      (D ⊓ (E ∈ᴮ a.trainNull) ≤ F ∈ᴮ b.trainNull)

def stageTestSection (a : ModelRiskCutNames B) (f t s U : bSet B) : B :=
  successSectionValue f a.obsGraph a.labelGraph a.obsCarrier a.labelCarrier t s a.testing U

def stageTestProbability (a : ModelRiskCutNames B) (f t s q : bSet B) : B :=
  sectionProbabilityValue f a.obsGraph a.labelGraph a.obsCarrier a.labelCarrier t s a.testing a.testMeasure q

theorem stageTestSection_eq_on {D : B} {a b : ModelRiskCutNames B}
    (f g t u s s' : bSet B) (hTest : D ≤ a.testing =ᴮ b.testing)
    (hSuccess : ∀ x : bSet B, D ⊓ (x ∈ᴮ a.testing) ⊓
      successAtValue f a.obsGraph a.labelGraph a.obsCarrier a.labelCarrier t s x =
      D ⊓ (x ∈ᴮ a.testing) ⊓ successAtValue g b.obsGraph b.labelGraph b.obsCarrier b.labelCarrier u s' x)
    (E : bSet B) :
    D ⊓ stageTestSection a f t s E = D ⊓ stageTestSection b g u s' E := by
  unfold stageTestSection successSectionValue
  apply ctxIInf
  intro x
  have he := (show _ = _ from hSuccess x)
  rw [inf_assoc,inf_assoc] at he
  have hq := he.trans (ctxInf (mem_eq_on hTest) rfl)
  exact ctxInf (ctxImp rfl hq) (ctxImp hq rfl)

theorem stageTestProbability_eq_on {D : B} {a b : ModelRiskCutNames B}
    (f g t u s s' : bSet B) (hMeasure : D ≤ a.testMeasure =ᴮ b.testMeasure)
    (hSections : ∀ E : bSet B, D ⊓ stageTestSection a f t s E = D ⊓ stageTestSection b g u s' E)
    (p : bSet B) :
    D ⊓ stageTestProbability a f t s p = D ⊓ stageTestProbability b g u s' p := by
  unfold stageTestProbability sectionProbabilityValue
  apply ctxISup
  intro E
  exact ctxInf (hSections E) (mem_eq_on hMeasure)

/-- Exact section data on corresponding training records. -/
structure TargetTestRelabeling {G : B} (a b : ModelRiskCutNames B)
    (R : TrainingRowLink G a.training b.training) (f g t u : bSet B) : Prop where
  section_eq : ∀ (D : B) (s s' E : bSet B), D ≤ G → D ≤ s ∈ᴮ a.training → D ≤ s' ∈ᴮ b.training →
    D ≤ R.related s s' → D ⊓ stageTestSection a f t s E = D ⊓ stageTestSection b g u s' E
  probability_eq : ∀ (D : B) (s s' p : bSet B), D ≤ G → D ≤ s ∈ᴮ a.training → D ≤ s' ∈ᴮ b.training →
    D ≤ R.related s s' → D ⊓ stageTestProbability a f t s p = D ⊓ stageTestProbability b g u s' p

set_option maxHeartbeats 1900000 in
theorem cellMass_le_of_trainingRelabel {G : B} {a b : ModelRiskCutNames B}
    (R : TrainingRowLink G a.training b.training)
    (events : TrainingEventsForward a b R) (hTyped : G ≤ bSet.is_function a.trainComplete a.reals a.trainMeasure)
    (hReals : G ≤ a.reals =ᴮ b.reals) (hFloor : G ≤ a.floor =ᴮ b.floor)
    (f g t u : bSet B) (scores : TargetTestRelabeling a b R f g t u) (m j p : bSet B) :
    G ⊓ ruleCellMass a f t m j p ≤ ruleCellMass b g u m j p := by
  let P (d : ModelRiskCutNames B) (rule target s : bSet B) : B :=
    ⨆ z : bSet B, (z ∈ᴮ d.reals) ⊓ (stageTestProbability d rule target s z ⊓
      (bSet.pair (bSet.pair m z) j ∈ᴮ d.floor))
  change (G ⊓ ⨆ E : bSet B, trainingEventValue a.training E (P a f t) ⊓
    (bSet.pair E p ∈ᴮ a.trainMeasure)) ≤
      ⨆ F : bSet B, trainingEventValue b.training F (P b g u) ⊓ (bSet.pair F p ∈ᴮ b.trainMeasure)
  rw [inf_iSup_eq']
  apply iSup_le
  intro E
  let D := G ⊓ (trainingEventValue a.training E (P a f t) ⊓ (bSet.pair E p ∈ᴮ a.trainMeasure))
  have hDG : D ≤ G := inf_le_left
  have hLookup : D ≤ bSet.pair E p ∈ᴮ a.trainMeasure := inf_le_right.trans inf_le_right
  have hE : D ≤ E ∈ᴮ a.trainComplete :=
    bSet.mem_left_of_prod_mem (bSet.mem_of_mem_subset (hDG.trans (hTyped.trans inf_le_right)) hLookup)
  obtain ⟨F,hFC,hF,hEvent,hMass,_⟩ := events.move D E hDG hE
  have hP : R.agrees D (P a f t) (P b g u) := by
    intro s s'
    let C := (D ⊓ ((s ∈ᴮ a.training) ⊓ (s' ∈ᴮ b.training))) ⊓ R.related s s'
    have hCG : C ≤ G := inf_le_left.trans (inf_le_left.trans hDG)
    have hsa : C ≤ s ∈ᴮ a.training := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have hsb : C ≤ s' ∈ᴮ b.training := inf_le_left.trans (inf_le_right.trans inf_le_right)
    have he : C ⊓ P a f t s = C ⊓ P b g u s' := by
      unfold P
      apply ctxISup
      intro z
      exact ctxInf (mem_eq_on (hCG.trans hReals))
        (ctxInf (scores.probability_eq C s s' z hCG hsa hsb inf_le_right) (mem_eq_on (hCG.trans hFloor)))
    exact le_inf (_root_.deduction.mp (he.le.trans inf_le_right))
      (_root_.deduction.mp (he.ge.trans inf_le_right))
  exact le_iSup_of_le F (le_inf
    (trainingEventValue_of_correspondence R hDG hF hP hEvent (inf_le_right.trans inf_le_left))
    ((le_inf le_rfl hLookup).trans (hMass p)))

theorem TargetTestRelabeling.symm {G : B} {a b : ModelRiskCutNames B}
    {R : TrainingRowLink G a.training b.training} {f g t u : bSet B}
    (scores : TargetTestRelabeling a b R f g t u) : TargetTestRelabeling b a R.symm g f u t := by
  exact ⟨fun D s s' E hD hs hs' hr => (scores.section_eq D s' s E hD hs' hs hr).symm,
    fun D s s' p hD hs hs' hr => (scores.probability_eq D s' s p hD hs' hs hr).symm⟩

theorem cellMass_eq_on_of_trainingRelabel {G : B} {a b : ModelRiskCutNames B}
    (R : TrainingRowLink G a.training b.training)
    (events : TrainingEventsForward a b R) (inverse : TrainingEventsForward b a R.symm)
    (hA : G ≤ bSet.is_function a.trainComplete a.reals a.trainMeasure)
    (hB : G ≤ bSet.is_function b.trainComplete b.reals b.trainMeasure)
    (hReals : G ≤ a.reals =ᴮ b.reals) (hFloor : G ≤ a.floor =ᴮ b.floor)
    (f g t u : bSet B) (scores : TargetTestRelabeling a b R f g t u) (m j p : bSet B) :
    G ⊓ ruleCellMass a f t m j p = G ⊓ ruleCellMass b g u m j p :=
  le_antisymm
    (le_inf inf_le_left (cellMass_le_of_trainingRelabel R events hA hReals hFloor f g t u scores m j p))
    (le_inf inf_le_left (cellMass_le_of_trainingRelabel R.symm inverse hB
      (bSet.bv_symm hReals) (bSet.bv_symm hFloor) g f u t scores.symm m j p))

set_option maxHeartbeats 1600000 in
theorem probabilityAdmissibility_le_of_trainingRelabel {G : B} {a b : ModelRiskCutNames B}
    (R : TrainingRowLink G a.training b.training) (events : TrainingEventsForward a b R)
    (hRat : G ≤ a.rationals =ᴮ b.rationals) (hReals : G ≤ a.reals =ᴮ b.reals)
    (hLess : G ≤ a.realRatLess =ᴮ b.realRatLess) (f g t u : bSet B)
    (scores : TargetTestRelabeling a b R f g t u) :
    G ⊓ probabilityAdmissibilityValue f a.obsGraph a.labelGraph a.obsCarrier a.labelCarrier t a.training a.testing
      a.trainComplete a.testMeasure a.rationals a.reals a.realRatLess ≤
    probabilityAdmissibilityValue g b.obsGraph b.labelGraph b.obsCarrier b.labelCarrier u b.training b.testing
      b.trainComplete b.testMeasure b.rationals b.reals b.realRatLess := by
  let P (d : ModelRiskCutNames B) (rule target s q : bSet B) : B :=
    ⨆ z : bSet B, (z ∈ᴮ d.reals) ⊓ (stageTestProbability d rule target s z ⊓
      (bSet.pair z q ∈ᴮ d.realRatLess))
  let admiss := probabilityAdmissibilityValue f a.obsGraph a.labelGraph a.obsCarrier a.labelCarrier t a.training a.testing
    a.trainComplete a.testMeasure a.rationals a.reals a.realRatLess
  change G ⊓ admiss ≤ ⨅ q : bSet B, (q ∈ᴮ b.rationals) ⟹
    ⨆ F : bSet B, (F ∈ᴮ b.trainComplete) ⊓ trainingEventValue b.training F (fun s => P b g u s q)
  apply le_iInf
  intro q
  rw [← _root_.deduction]
  let D := (G ⊓ admiss) ⊓ (q ∈ᴮ b.rationals)
  have hDG : D ≤ G := inf_le_left.trans inf_le_left
  have hq : D ≤ q ∈ᴮ a.rationals := bSet.mem_congr bSet.bv_refl (bSet.bv_symm (hDG.trans hRat)) inf_le_right
  have hE : D ≤ ⨆ E : bSet B, (E ∈ᴮ a.trainComplete) ⊓ trainingEventValue a.training E (fun s => P a f t s q) :=
    (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ q))) hq).trans bv_imp_elim
  refine (le_inf le_rfl hE).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro E
  let D' := D ⊓ ((E ∈ᴮ a.trainComplete) ⊓ trainingEventValue a.training E (fun s => P a f t s q))
  have hD'G : D' ≤ G := inf_le_left.trans hDG
  obtain ⟨F,hFC,hF,hEvent,_,_⟩ := events.move D' E hD'G (inf_le_right.trans inf_le_left)
  have hP : R.agrees D' (fun s => P a f t s q) (fun s => P b g u s q) := by
    intro s s'
    let C := (D' ⊓ ((s ∈ᴮ a.training) ⊓ (s' ∈ᴮ b.training))) ⊓ R.related s s'
    have hCG : C ≤ G := inf_le_left.trans (inf_le_left.trans hD'G)
    have hsa : C ≤ s ∈ᴮ a.training := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have hsb : C ≤ s' ∈ᴮ b.training := inf_le_left.trans (inf_le_right.trans inf_le_right)
    have he : C ⊓ P a f t s q = C ⊓ P b g u s' q := by
      unfold P
      apply ctxISup
      intro z
      exact ctxInf (mem_eq_on (hCG.trans hReals))
        (ctxInf (scores.probability_eq C s s' z hCG hsa hsb inf_le_right) (mem_eq_on (hCG.trans hLess)))
    exact le_inf (_root_.deduction.mp (he.le.trans inf_le_right))
      (_root_.deduction.mp (he.ge.trans inf_le_right))
  exact le_iSup_of_le F (le_inf hFC
    (trainingEventValue_of_correspondence R hD'G hF hP hEvent (inf_le_right.trans inf_le_right)))

open private neg_of_iff_on from A4RiskCutRelabeling in
set_option maxHeartbeats 1900000 in
theorem sectionAdmissibility_le_of_trainingRelabel {G : B} {a b : ModelRiskCutNames B}
    (R : TrainingRowLink G a.training b.training) (events : TrainingEventsForward a b R)
    (hNull : G ≤ a.trainNull ⊆ᴮ a.trainComplete) (hTest : G ≤ a.testComplete =ᴮ b.testComplete)
    (f g t u : bSet B) (scores : TargetTestRelabeling a b R f g t u) :
    G ⊓ sectionAdmissibilityValue f a.obsGraph a.labelGraph a.obsCarrier a.labelCarrier t a.training a.testing
      a.trainNull a.testComplete ≤
    sectionAdmissibilityValue g b.obsGraph b.labelGraph b.obsCarrier b.labelCarrier u b.training b.testing
      b.trainNull b.testComplete := by
  let tests (d : ModelRiskCutNames B) (rule target E : bSet B) : B :=
    ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ ((s ∈ᴮ E)ᶜ ⟹
      ⨆ U : bSet B, (U ∈ᴮ d.testComplete) ⊓ stageTestSection d rule target s U)
  change (G ⊓ ⨆ E : bSet B, (E ∈ᴮ a.trainNull) ⊓ tests a f t E) ≤
    ⨆ F : bSet B, (F ∈ᴮ b.trainNull) ⊓ tests b g u F
  rw [inf_iSup_eq']
  apply iSup_le
  intro E
  let D := G ⊓ ((E ∈ᴮ a.trainNull) ⊓ tests a f t E)
  have hDG : D ≤ G := inf_le_left
  have hN : D ≤ E ∈ᴮ a.trainNull := inf_le_right.trans inf_le_left
  have hE := bSet.mem_of_mem_subset (hDG.trans hNull) hN
  obtain ⟨F,_,_,hEvent,_,hNull'⟩ := events.move D E hDG hE
  refine le_iSup_of_le F (le_inf ((le_inf le_rfl hN).trans hNull') ?_)
  apply le_iInf
  intro s'
  rw [← _root_.deduction,← _root_.deduction]
  let C := (D ⊓ (s' ∈ᴮ b.training)) ⊓ (s' ∈ᴮ F)ᶜ
  have hCD : C ≤ D := inf_le_left.trans inf_le_left
  have hCG : C ≤ G := hCD.trans hDG
  have hs' : C ≤ s' ∈ᴮ b.training := inf_le_left.trans inf_le_right
  obtain ⟨s,hs,hr⟩ := R.back C s' hCG hs'
  have e := agrees_on_apply R hEvent hCD hs hs' hr
  have ne : C ≤ (s ∈ᴮ E)ᶜ := neg_of_iff_on (le_inf (e.trans biimp_mpr) (e.trans biimp_mp)) inf_le_right
  have hTests : C ≤ tests a f t E := hCD.trans (inf_le_right.trans inf_le_right)
  have hAt := (le_inf (hTests.trans (iInf_le _ s)) hs).trans bv_imp_elim
  have hOld : C ≤ ⨆ U : bSet B, (U ∈ᴮ a.testComplete) ⊓ stageTestSection a f t s U :=
    (le_inf hAt ne).trans bv_imp_elim
  refine (le_inf le_rfl hOld).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro U
  apply le_iSup_of_le U
  exact le_inf (bSet.mem_congr bSet.bv_refl (inf_le_left.trans (hCG.trans hTest))
    (inf_le_right.trans inf_le_left))
    ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans_eq
      (scores.section_eq C s s' U hCG hs hs' hr) |>.trans inf_le_right)

#print axioms stageTestSection_eq_on
#print axioms stageTestProbability_eq_on
#print axioms cellMass_le_of_trainingRelabel
#print axioms probabilityAdmissibility_le_of_trainingRelabel
#print axioms sectionAdmissibility_le_of_trainingRelabel
end A4SectionRisk
