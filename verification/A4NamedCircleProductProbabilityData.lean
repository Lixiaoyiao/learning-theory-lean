import A4NamedCircleProductProbability
import A4NamedCircleRiskData

/-! Lift the actual marked-circle label and observation graphs across all
tasks. The input and output tuple order is the order of the sampled data. -/

open LeanPapers.DirectSums.Risk A4RationalCovers A4SectionRisk A4GridNaturalGraphs
open Fol Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

set_option maxHeartbeats 900000

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

theorem namedCircleTuple_entry_eq {I : Type} {Γ : B I} (r : ℕ) (f g : Fin r → Name I)
    (h : Γ ≤ circleTupleName r f =ᴮ circleTupleName r g) : ∀ i, Γ ≤ f i =ᴮ g i := by
  induction r with
  | zero => exact fun i => Fin.elim0 i
  | succ r ih =>
    have hp := bSet.pair_eq_pair_iff.mp h
    exact Fin.cases hp.1 (ih (f ∘ Fin.succ) (g ∘ Fin.succ) hp.2)

private theorem namedCircleTuple_select {I : Type} {Γ : B I} (X : Name I) (r : ℕ) {z : Name I}
    (h : Γ ≤ z ∈ᴮ circleTupleCarrier X r) :
    ∃ f : Fin r → Name I, (∀ i, Γ ≤ f i ∈ᴮ X) ∧ Γ ≤ z =ᴮ circleTupleName r f := by
  induction r generalizing z with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,bSet.bv_symm (bSet.eq_of_mem_singleton h)⟩
  | succ r ih =>
    obtain ⟨x,hx,xs,hxs,hz⟩ := bSet.mem_prod_iff₂.mp h
    obtain ⟨f,hf,hRep⟩ := ih hxs
    have hcons : circleTupleName (r+1) (Fin.cons x f) = bSet.pair x (circleTupleName r f) := by
      simp only [circleTupleName,Fin.cons_zero,Function.comp_def,Fin.cons_succ]
    exact ⟨Fin.cons x f,Fin.cases hx hf,by rw [hcons]; exact bSet.bv_trans hz (bSet.pair_congr bSet.bv_refl hRep)⟩

private structure RowReadings (I : Type) (r : ℕ) where
  targets : Fin r → Name I
  training : Fin r → Name I
  testing : Fin r → Name I
  outputs : Fin r → Name I

private def rowKey {I : Type} (t s x : Name I) : Name I := bSet.pair t (bSet.pair s x)

private def rowProductDomain {I : Type} (T S X : Name I) (r : ℕ) : Name I :=
  bSet.prod (circleTupleCarrier T r) (bSet.prod (circleTupleCarrier S r) (circleTupleCarrier X r))

private def tupleKey {I : Type} {r : ℕ} (F : RowReadings I r) : Name I :=
  rowKey (circleTupleName r F.targets) (circleTupleName r F.training) (circleTupleName r F.testing)

private def rowProductValue {I : Type} (E : Name I) (r : ℕ) (z : Name I) : B I :=
  ⨆ F : RowReadings I r, (z =ᴮ bSet.pair (tupleKey F) (circleTupleName r F.outputs)) ⊓
    ⨅ i, bSet.pair (rowKey (F.targets i) (F.training i) (F.testing i)) (F.outputs i) ∈ᴮ E

private theorem rowProductValue_ext {I : Type} (E : Name I) (r : ℕ) : bSet.B_ext (rowProductValue E r) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)

private def rowProductGraph {I : Type} (T S X Y E : Name I) (r : ℕ) : Name I :=
  let U := bSet.prod (rowProductDomain T S X r) (circleTupleCarrier Y r)
  bSet.subset.mk (u := U) (fun i => rowProductValue E r (U.func i))

private theorem rowProductGraph_mem {I : Type} (T S X Y E z : Name I) (r : ℕ) :
    (z ∈ᴮ rowProductGraph T S X Y E r) =
      (z ∈ᴮ bSet.prod (rowProductDomain T S X r) (circleTupleCarrier Y r)) ⊓ rowProductValue E r z :=
  A4Borel.comprehension_mem_value _ _ (rowProductValue_ext E r) z

private theorem sameTupleKeys_row {I : Type} {r : ℕ} {Γ : B I} (F H : RowReadings I r)
    (heq : Γ ≤ tupleKey F =ᴮ tupleKey H) (i : Fin r) :
    Γ ≤ rowKey (F.targets i) (F.training i) (F.testing i) =ᴮ
      rowKey (H.targets i) (H.training i) (H.testing i) := by
  obtain ⟨ht,hrest⟩ := bSet.pair_eq_pair_iff.mp heq
  obtain ⟨hs,hx⟩ := bSet.pair_eq_pair_iff.mp hrest
  exact bSet.pair_congr (namedCircleTuple_entry_eq _ _ _ ht i)
    (bSet.pair_congr (namedCircleTuple_entry_eq _ _ _ hs i) (namedCircleTuple_entry_eq _ _ _ hx i))

private theorem rowProductValue_at {I : Type} {r : ℕ} (E : Name I) (F : RowReadings I r) :
    rowProductValue E r (bSet.pair (tupleKey F) (circleTupleName r F.outputs)) =
      ⨅ i, bSet.pair (rowKey (F.targets i) (F.training i) (F.testing i)) (F.outputs i) ∈ᴮ E := by
  apply le_antisymm
  · apply iSup_le
    intro H
    apply le_iInf
    intro i
    have heq := bSet.pair_eq_pair_iff.mp (inf_le_left :
      ((bSet.pair (tupleKey F) (circleTupleName r F.outputs) =ᴮ
        bSet.pair (tupleKey H) (circleTupleName r H.outputs)) ⊓
          (⨅ j, bSet.pair (rowKey (H.targets j) (H.training j) (H.testing j)) (H.outputs j) ∈ᴮ E)) ≤ _)
    have hKey := bSet.bv_symm (sameTupleKeys_row F H heq.1 i)
    have hOut := bSet.bv_symm (namedCircleTuple_entry_eq _ _ _ heq.2 i)
    exact bSet.mem_congr (bSet.pair_congr hKey hOut) bSet.bv_refl (inf_le_right.trans (iInf_le _ i))
  · exact le_iSup_of_le F (le_inf bSet.bv_refl le_rfl)

private theorem rowProductGraph_at {I : Type} {r : ℕ} {Γ : B I} (T S X Y E : Name I) (F : RowReadings I r)
    (ht : ∀ i, Γ ≤ F.targets i ∈ᴮ T) (hs : ∀ i, Γ ≤ F.training i ∈ᴮ S)
    (hx : ∀ i, Γ ≤ F.testing i ∈ᴮ X) (ha : ∀ i, Γ ≤ F.outputs i ∈ᴮ Y) :
    Γ ⊓ (bSet.pair (tupleKey F) (circleTupleName r F.outputs) ∈ᴮ rowProductGraph T S X Y E r) =
    Γ ⊓ ⨅ i, bSet.pair (rowKey (F.targets i) (F.training i) (F.testing i)) (F.outputs i) ∈ᴮ E := by
  have hK : Γ ≤ tupleKey F ∈ᴮ rowProductDomain T S X r :=
    bSet.prod_mem (circleTupleName_mem _ _ _ ht)
      (bSet.prod_mem (circleTupleName_mem _ _ _ hs) (circleTupleName_mem _ _ _ hx))
  have hType : Γ ≤ bSet.pair (tupleKey F) (circleTupleName r F.outputs) ∈ᴮ
      bSet.prod (rowProductDomain T S X r) (circleTupleCarrier Y r) :=
    bSet.prod_mem hK (circleTupleName_mem _ _ _ ha)
  rw [rowProductGraph_mem,rowProductValue_at,← inf_assoc,inf_eq_left.mpr hType]

private theorem rowProductGraph_total {I : Type} (T S X Y E : Name I) (r : ℕ)
    (hRow : ∀ t s x {Γ : B I}, Γ ≤ t ∈ᴮ T → Γ ≤ s ∈ᴮ S → Γ ≤ x ∈ᴮ X →
      Γ ≤ ⨆ a : Name I, (a ∈ᴮ Y) ⊓ (bSet.pair (rowKey t s x) a ∈ᴮ E))
    {Γ : B I} {t s x : Name I} (ht : Γ ≤ t ∈ᴮ circleTupleCarrier T r)
    (hs : Γ ≤ s ∈ᴮ circleTupleCarrier S r) (hx : Γ ≤ x ∈ᴮ circleTupleCarrier X r) :
    Γ ≤ ⨆ a : Name I, (a ∈ᴮ circleTupleCarrier Y r) ⊓
      (bSet.pair (rowKey t s x) a ∈ᴮ rowProductGraph T S X Y E r) := by
  obtain ⟨ts,hts,hTrepr⟩ := namedCircleTuple_select T r ht
  obtain ⟨ss,hss,hSrepr⟩ := namedCircleTuple_select S r hs
  obtain ⟨xs,hxs,hXrepr⟩ := namedCircleTuple_select X r hx
  have hPick (i : Fin r) : ∃ a : Name I, Γ ≤ (a ∈ᴮ Y) ⊓ (bSet.pair (rowKey (ts i) (ss i) (xs i)) a ∈ᴮ E) :=
    bSet.exists_convert (hRow _ _ _ (hts i) (hss i) (hxs i))
      (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  choose ys hys using hPick
  let F : RowReadings I r := ⟨ts,ss,xs,ys⟩
  have hA : Γ ≤ circleTupleName r ys ∈ᴮ circleTupleCarrier Y r :=
    circleTupleName_mem _ _ _ (fun i => (hys i).trans inf_le_left)
  have hK : Γ ≤ tupleKey F ∈ᴮ rowProductDomain T S X r :=
    bSet.prod_mem (circleTupleName_mem _ _ _ hts)
      (bSet.prod_mem (circleTupleName_mem _ _ _ hss) (circleTupleName_mem _ _ _ hxs))
  have hPair : Γ ≤ bSet.pair (tupleKey F) (circleTupleName r ys) ∈ᴮ rowProductGraph T S X Y E r := by
    rw [rowProductGraph_mem,show rowProductValue E r (bSet.pair (tupleKey F) (circleTupleName r ys)) =
      (⨅ i, bSet.pair (rowKey (ts i) (ss i) (xs i)) (ys i) ∈ᴮ E) from rowProductValue_at E F]
    exact le_inf (bSet.prod_mem hK hA) (le_iInf fun i => (hys i).trans inf_le_right)
  have heq : Γ ≤ rowKey t s x =ᴮ tupleKey F :=
    bSet.pair_congr hTrepr (bSet.pair_congr hSrepr hXrepr)
  exact le_iSup_of_le (circleTupleName r ys) (le_inf hA
    (bSet.mem_congr (bSet.pair_congr (bSet.bv_symm heq) bSet.bv_refl) bSet.bv_refl hPair))

private theorem rowProductGraph_unique {I : Type} (T S X Y E : Name I) (r : ℕ)
    (hRow : ∀ t s x a b {Γ : B I}, Γ ≤ bSet.pair (rowKey t s x) a ∈ᴮ E →
      Γ ≤ bSet.pair (rowKey t s x) b ∈ᴮ E → Γ ≤ a =ᴮ b)
    {Γ : B I} {k l a b : Name I}
    (hk : Γ ≤ bSet.pair k a ∈ᴮ rowProductGraph T S X Y E r)
    (hl : Γ ≤ bSet.pair l b ∈ᴮ rowProductGraph T S X Y E r) (heq : Γ ≤ k =ᴮ l) : Γ ≤ a =ᴮ b := by
  simp only [rowProductGraph_mem] at hk hl
  refine (le_inf (le_inf (hk.trans inf_le_right) (hl.trans inf_le_right)) heq).trans ?_
  unfold rowProductValue
  rw [iSup_inf_iSup,iSup_inf_eq]
  apply iSup_le
  rintro ⟨F,H⟩
  let Δ := (((bSet.pair k a =ᴮ bSet.pair (tupleKey F) (circleTupleName r F.outputs)) ⊓
    (⨅ i, bSet.pair (rowKey (F.targets i) (F.training i) (F.testing i)) (F.outputs i) ∈ᴮ E)) ⊓
      ((bSet.pair l b =ᴮ bSet.pair (tupleKey H) (circleTupleName r H.outputs)) ⊓
    (⨅ i, bSet.pair (rowKey (H.targets i) (H.training i) (H.testing i)) (H.outputs i) ∈ᴮ E))) ⊓ (k =ᴮ l)
  change Δ ≤ a =ᴮ b
  obtain ⟨hk,ha⟩ := bSet.pair_eq_pair_iff.mp (inf_le_left.trans (inf_le_left.trans inf_le_left) : Δ ≤ _)
  obtain ⟨hl,hb⟩ := bSet.pair_eq_pair_iff.mp (inf_le_left.trans (inf_le_right.trans inf_le_left) : Δ ≤ _)
  have hKeys : Δ ≤ tupleKey F =ᴮ tupleKey H :=
    bSet.bv_trans (bSet.bv_symm hk) (bSet.bv_trans inf_le_right hl)
  have hOut : Δ ≤ circleTupleName r F.outputs =ᴮ circleTupleName r H.outputs := by
    apply namedCircleTuple_congr
    intro i
    have hF : Δ ≤ bSet.pair (rowKey (F.targets i) (F.training i) (F.testing i)) (F.outputs i) ∈ᴮ E :=
      inf_le_left.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ i)))
    have hH : Δ ≤ bSet.pair (rowKey (H.targets i) (H.training i) (H.testing i)) (H.outputs i) ∈ᴮ E :=
      inf_le_left.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ i)))
    exact hRow _ _ _ _ _ hF
      (bSet.mem_congr (bSet.pair_congr (bSet.bv_symm (sameTupleKeys_row F H hKeys i)) bSet.bv_refl) bSet.bv_refl hH)
  exact bSet.bv_trans ha (bSet.bv_trans hOut (bSet.bv_symm hb))

private theorem rowProductGraph_is_function {I : Type} (T S X Y E : Name I) (r : ℕ)
    (hRows : ∀ t s x {Γ : B I}, Γ ≤ t ∈ᴮ T → Γ ≤ s ∈ᴮ S → Γ ≤ x ∈ᴮ X →
      Γ ≤ ⨆ a : Name I, (a ∈ᴮ Y) ⊓ (bSet.pair (rowKey t s x) a ∈ᴮ E))
    (hUnique : ∀ t s x a b {Γ : B I}, Γ ≤ bSet.pair (rowKey t s x) a ∈ᴮ E →
      Γ ≤ bSet.pair (rowKey t s x) b ∈ᴮ E → Γ ≤ a =ᴮ b) :
    (⊤ : B I) ≤ bSet.is_function (rowProductDomain T S X r) (circleTupleCarrier Y r)
      (rowProductGraph T S X Y E r) := by
  refine le_inf (le_inf ?_ ?_) bSet.subset.mk_subset
  · refine le_iInf fun k => le_iInf fun l => le_iInf fun a => le_iInf fun b => ?_
    rw [← _root_.deduction,top_inf_eq,← _root_.deduction]
    exact rowProductGraph_unique T S X Y E r hUnique (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) inf_le_right
  · apply le_iInf
    intro k
    rw [← _root_.deduction,top_inf_eq]
    let Γ := (k ∈ᴮ rowProductDomain T S X r)
    have hDom : Γ ≤ k ∈ᴮ bSet.prod (circleTupleCarrier T r)
        (bSet.prod (circleTupleCarrier S r) (circleTupleCarrier X r)) := le_rfl
    obtain ⟨t,ht,z,hz,hk⟩ := bSet.mem_prod_iff₂.mp hDom
    obtain ⟨s,hs,x,hx,hz⟩ := bSet.mem_prod_iff₂.mp hz
    have heq : Γ ≤ k =ᴮ rowKey t s x := bSet.bv_trans hk (bSet.pair_congr bSet.bv_refl hz)
    have h := rowProductGraph_total T S X Y E r hRows ht hs hx
    refine (le_inf le_rfl h).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro a
    apply le_iSup_of_le a
    refine le_inf (inf_le_right.trans inf_le_left) ?_
    exact bSet.mem_congr (bSet.pair_congr (bSet.bv_symm (inf_le_left.trans heq)) bSet.bv_refl)
      bSet.bv_refl (inf_le_right.trans inf_le_right)

/-- The product observation graph returns the task-major rectangle of
training labels. It keeps exactly the single-task observation of each row. -/
def markedCircleProductObservationGraph {I : Type} (T : Name I) (r n : ℕ) : Name I :=
  rowProductGraph (markedCircleTargetCarrier T) (markedCircleIIDCarrier I n) (markedCircleInputCarrier I)
    (circleTupleCarrier (markedCircleLabelCarrier I) n) (markedCircleObservationGraph T n) r

/-- The product truth graph returns the vector of test labels. -/
def markedCircleProductLabelGraph {I : Type} (T : Name I) (r n : ℕ) : Name I :=
  rowProductGraph (markedCircleTargetCarrier T) (markedCircleIIDCarrier I n) (markedCircleInputCarrier I)
    (markedCircleLabelCarrier I) (markedCircleLabelGraph T (markedCircleIIDCarrier I n)) r

/-- Membership of a represented product observation is precisely the
conjunction of the single-task observation memberships under the typing condition. -/
theorem markedCircleProductObservationGraph_rows {I : Type} {Γ : B I} (T : Name I) (r n : ℕ)
    (t s x a : Fin r → Name I)
    (ht : ∀ i, Γ ≤ t i ∈ᴮ markedCircleTargetCarrier T) (hs : ∀ i, Γ ≤ s i ∈ᴮ markedCircleIIDCarrier I n)
    (hx : ∀ i, Γ ≤ x i ∈ᴮ markedCircleInputCarrier I)
    (ha : ∀ i, Γ ≤ a i ∈ᴮ circleTupleCarrier (markedCircleLabelCarrier I) n) :
    Γ ⊓ (bSet.pair (bSet.pair (circleTupleName r t) (bSet.pair (circleTupleName r s) (circleTupleName r x)))
      (circleTupleName r a) ∈ᴮ markedCircleProductObservationGraph T r n) =
    Γ ⊓ ⨅ i, bSet.pair (bSet.pair (t i) (bSet.pair (s i) (x i))) (a i) ∈ᴮ markedCircleObservationGraph T n :=
  rowProductGraph_at _ _ _ _ _ ⟨t,s,x,a⟩ ht hs hx ha

/-- Changing the test vector preserves the actual training observations
of every column. -/
theorem markedCircleProductObservationGraph_changeTest {I : Type} {Γ : B I} (T : Name I) (r n : ℕ)
    (t s x x' a : Fin r → Name I)
    (ht : ∀ i, Γ ≤ t i ∈ᴮ markedCircleTargetCarrier T) (hs : ∀ i, Γ ≤ s i ∈ᴮ markedCircleIIDCarrier I n)
    (hx : ∀ i, Γ ≤ x i ∈ᴮ markedCircleInputCarrier I) (hx' : ∀ i, Γ ≤ x' i ∈ᴮ markedCircleInputCarrier I)
    (ha : ∀ i, Γ ≤ a i ∈ᴮ circleTupleCarrier (markedCircleLabelCarrier I) n)
    (h : Γ ≤ bSet.pair (bSet.pair (circleTupleName r t) (bSet.pair (circleTupleName r s) (circleTupleName r x)))
      (circleTupleName r a) ∈ᴮ markedCircleProductObservationGraph T r n) :
    Γ ≤ bSet.pair (bSet.pair (circleTupleName r t) (bSet.pair (circleTupleName r s) (circleTupleName r x')))
      (circleTupleName r a) ∈ᴮ markedCircleProductObservationGraph T r n := by
  have hRows := (le_inf le_rfl h).trans_eq (markedCircleProductObservationGraph_rows T r n t s x a ht hs hx ha)
  have hNew (i : Fin r) := markedCircleObservationGraph_changeTest T n (t i) (s i) (x i) (a i) (x' i)
    ((hRows.trans inf_le_right).trans (iInf_le _ i)) (hx' i)
  exact ((le_inf le_rfl (le_iInf hNew)).trans_eq (markedCircleProductObservationGraph_rows T r n t s x' a ht hs hx' ha).symm).trans inf_le_right

/-- Membership of a represented product label is precisely the conjunction
of the single-task truth memberships under the typing condition. -/
theorem markedCircleProductLabelGraph_rows {I : Type} {Γ : B I} (T : Name I) (r n : ℕ)
    (t s x a : Fin r → Name I)
    (ht : ∀ i, Γ ≤ t i ∈ᴮ markedCircleTargetCarrier T) (hs : ∀ i, Γ ≤ s i ∈ᴮ markedCircleIIDCarrier I n)
    (hx : ∀ i, Γ ≤ x i ∈ᴮ markedCircleInputCarrier I) (ha : ∀ i, Γ ≤ a i ∈ᴮ markedCircleLabelCarrier I) :
    Γ ⊓ (bSet.pair (bSet.pair (circleTupleName r t) (bSet.pair (circleTupleName r s) (circleTupleName r x)))
      (circleTupleName r a) ∈ᴮ markedCircleProductLabelGraph T r n) =
    Γ ⊓ ⨅ i, bSet.pair (bSet.pair (t i) (bSet.pair (s i) (x i))) (a i) ∈ᴮ
      markedCircleLabelGraph T (markedCircleIIDCarrier I n) :=
  rowProductGraph_at _ _ _ _ _ ⟨t,s,x,a⟩ ht hs hx ha

/-- All actual product risk ports. The test law consists of one draw for
each task and the training law consists of the task-major rectangular sample. -/
def markedCircleProductRiskNames {I : Type} (T : Name I) (r n : ℕ) : RiskCutNames I :=
  let d := markedCircleRiskNames T n
  { d with
    obsGraph := markedCircleProductObservationGraph T r n
    labelGraph := markedCircleProductLabelGraph T r n
    obsCarrier := circleTupleCarrier (circleTupleCarrier (markedCircleLabelCarrier I) n) r
    labelCarrier := circleTupleCarrier (markedCircleLabelCarrier I) r
    targets := circleTupleCarrier (markedCircleTargetCarrier T) r
    training := markedCircleProductTrainCarrier I r n
    testing := markedCircleIIDCarrier I r
    trainNull := markedCircleProductTrainNullFamily I r n
    testComplete := markedCircleIIDCompletedFamily I r
    trainComplete := markedCircleProductTrainCompletedFamily I r n
    testMeasure := markedCircleIIDProbabilityGraph I r
    trainMeasure := markedCircleProductTrainProbabilityGraph I r n }

theorem markedCircleProductRiskNames_probabilities {I : Type} (T : Name I) (r n : ℕ) :
    let d := markedCircleProductRiskNames T r n
    (⊤ : B I) ≤ bSet.is_function d.testComplete d.reals d.testMeasure ⊓
      bSet.is_function d.trainComplete d.reals d.trainMeasure :=
  le_inf (markedCircleIIDProbabilityGraph_is_function I r) (markedCircleProductTrainProbabilityGraph_is_function I r n)

theorem markedCircleProductRiskNames_observations {I : Type} (T : Name I) (r n : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) :
    let d := markedCircleProductRiskNames T r n
    (⊤ : B I) ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph :=
  rowProductGraph_is_function _ _ _ _ _ _
    (fun t s x _ ht hs hx => markedCircleObservationGraph_total T n hT t s x ht hs hx)
    (fun t s x a b _ ha hb => markedCircleObservationGraph_unique T n t s x a b ha hb)

theorem markedCircleProductRiskNames_labels {I : Type} (T : Name I) (r n : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) :
    let d := markedCircleProductRiskNames T r n
    (⊤ : B I) ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph :=
  rowProductGraph_is_function _ _ _ _ _ _
    (fun t s x _ ht hs hx => markedCircleLabelGraph_total T _ hT t s x ht hs hx)
    (fun _ _ _ _ _ _ ha hb => bSet.eq_of_is_func_of_eq (le_top.trans (markedCircleLabelGraph_is_func T _))
      bSet.bv_refl ha hb)

theorem markedCircleProductRiskNames_sectionProbability {I : Type} (T : Name I) (r n : ℕ) (rule t s p : Name I) :
    let d := markedCircleProductRiskNames T r n
    sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure p =
      (bSet.pair (actualSuccessSection rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing) p
        ∈ᴮ markedCircleIIDProbabilityGraph I r) :=
  sectionProbabilityValue_actualLookup _ _ _ _ _ _ _ _ _ _

theorem markedCircleProductRiskNames_upper_realize {I : Type} (T : Name I) (r n : ℕ) (p : Name I) :
    boolean_realize_bounded_formula (S := V (B I)) ((markedCircleProductRiskNames T r n).arguments p)
      riskUpperFormula DVec.nil = riskUpperValue (markedCircleProductRiskNames T r n) p := riskUpperFormula_realize _ _

theorem markedCircleProductRiskNames_lower_realize {I : Type} (T : Name I) (r n : ℕ) (p : Name I) :
    boolean_realize_bounded_formula (S := V (B I)) ((markedCircleProductRiskNames T r n).arguments p)
      riskLowerFormula DVec.nil = riskLowerValue (markedCircleProductRiskNames T r n) p := riskLowerFormula_realize _ _

#print axioms markedCircleProductRiskNames_probabilities
#print axioms markedCircleProductObservationGraph_rows
#print axioms markedCircleProductLabelGraph_rows
#print axioms markedCircleProductRiskNames_observations
#print axioms markedCircleProductRiskNames_labels
#print axioms markedCircleProductRiskNames_sectionProbability
#print axioms markedCircleProductRiskNames_upper_realize
#print axioms markedCircleProductRiskNames_lower_realize

end A4MarkedCircle
