import A4NamedCircleLabels

/-! The complete training observation, assembled from the actual test-label graph. -/

open LeanPapers.DirectSums.Risk A4RationalCovers
open Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4MarkedCircle

set_option maxHeartbeats 1500000

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private def oneLabel {I : Type} (T t x y : Name I) : B I :=
  bSet.pair (bSet.pair t (bSet.pair ∅ x)) y ∈ᴮ markedCircleLabelGraph T (circleTupleCarrier (markedCircleInputCarrier I) 0)

private def trainingLabelsValue {I : Type} (T : Name I) : ℕ → Name I → Name I → Name I → B I
  | 0, _, s, a => (s =ᴮ ∅) ⊓ (a =ᴮ ∅)
  | n+1, t, s, a => ⨆ (x : Name I) (xs : Name I) (y : Name I) (ys : Name I),
      ((s =ᴮ bSet.pair x xs) ⊓ (a =ᴮ bSet.pair y ys)) ⊓
      (oneLabel T t x y ⊓ trainingLabelsValue T n t xs ys)

private theorem oneLabel_ext_target {I : Type} (T x y : Name I) : bSet.B_ext (fun t => oneLabel T t x y) := by
  intro t t'
  exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr inf_le_left bSet.bv_refl) bSet.bv_refl)
    bSet.bv_refl inf_le_right

private theorem trainingLabels_ext_target {I : Type} (T : Name I) (n : ℕ) (s a : Name I) :
    bSet.B_ext (fun t => trainingLabelsValue T n t s a) := by
  induction n generalizing s a with
  | zero => exact bSet.B_ext_const
  | succ n ih =>
    exact bSet.B_ext_iSup (h := fun x => bSet.B_ext_iSup (h := fun xs => bSet.B_ext_iSup (h := fun y =>
      bSet.B_ext_iSup (h := fun ys => bSet.B_ext_inf bSet.B_ext_const
        (bSet.B_ext_inf (oneLabel_ext_target T x y) (ih xs ys))))))

private theorem trainingLabels_ext_train {I : Type} (T : Name I) (n : ℕ) (t a : Name I) :
    bSet.B_ext (fun s => trainingLabelsValue T n t s a) := by
  cases n with
  | zero => exact bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const
  | succ n =>
    exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
      bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)
        bSet.B_ext_const))))

private theorem trainingLabels_ext_output {I : Type} (T : Name I) (n : ℕ) (t s : Name I) :
    bSet.B_ext (fun a => trainingLabelsValue T n t s a) := by
  cases n with
  | zero => exact bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left
  | succ n =>
    exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
      bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left)
        bSet.B_ext_const))))

private theorem namedTrainingLabelExists {I : Type} (T : Name I) (n : ℕ) {t s : Name I} {Γ : B I}
    (hSub : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T)
    (hs : Γ ≤ s ∈ᴮ circleTupleCarrier (markedCircleInputCarrier I) n) :
    ∃ a : Name I, (Γ ≤ a ∈ᴮ circleTupleCarrier (markedCircleLabelCarrier I) n) ∧
      Γ ≤ trainingLabelsValue T n t s a := by
  induction n generalizing s with
  | zero =>
    refine ⟨∅,bSet.mem_singleton_of_eq bSet.bv_refl,le_inf ?_ bSet.bv_refl⟩
    exact bSet.bv_symm (bSet.eq_of_mem_singleton hs)
  | succ n ih =>
    obtain ⟨x,hx,xs,hxs,hsx⟩ := bSet.mem_prod_iff₂.mp hs
    let emptyTrain := circleTupleCarrier (markedCircleInputCarrier I) 0
    have hEmpty : Γ ≤ (∅ : Name I) ∈ᴮ emptyTrain := bSet.mem_singleton_of_eq bSet.bv_refl
    have hFirst := markedCircleLabelGraph_total T emptyTrain hSub t ∅ x ht hEmpty hx
    obtain ⟨y,hy⟩ := bSet.exists_convert hFirst (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
    obtain ⟨ys,hys,hTail⟩ := ih hxs
    refine ⟨bSet.pair y ys,bSet.prod_mem (hy.trans inf_le_left) hys,?_⟩
    exact le_iSup_of_le x (le_iSup_of_le xs (le_iSup_of_le y (le_iSup_of_le ys
      (le_inf (le_inf hsx bSet.bv_refl) (le_inf (hy.trans inf_le_right) hTail)))))

private theorem namedTrainingLabels_unique {I : Type} (T : Name I) (n : ℕ) {t s a b : Name I} {Γ : B I}
    (ha : Γ ≤ trainingLabelsValue T n t s a) (hb : Γ ≤ trainingLabelsValue T n t s b) : Γ ≤ a =ᴮ b := by
  induction n generalizing s a b Γ with
  | zero => exact bSet.bv_trans (ha.trans inf_le_right) (bSet.bv_symm (hb.trans inf_le_right))
  | succ n ih =>
    refine (le_inf ha hb).trans ?_
    simp only [trainingLabelsValue]
    rw [iSup_inf_eq']
    apply iSup_le
    intro x
    rw [iSup_inf_eq']
    apply iSup_le
    intro xs
    rw [iSup_inf_eq']
    apply iSup_le
    intro y
    rw [iSup_inf_eq']
    apply iSup_le
    intro ys
    rw [inf_iSup_eq']
    apply iSup_le
    intro x'
    rw [inf_iSup_eq']
    apply iSup_le
    intro xs'
    rw [inf_iSup_eq']
    apply iSup_le
    intro y'
    rw [inf_iSup_eq']
    apply iSup_le
    intro ys'
    let Δ := (((s =ᴮ bSet.pair x xs) ⊓ (a =ᴮ bSet.pair y ys)) ⊓
      (oneLabel T t x y ⊓ trainingLabelsValue T n t xs ys)) ⊓
      (((s =ᴮ bSet.pair x' xs') ⊓ (b =ᴮ bSet.pair y' ys')) ⊓
        (oneLabel T t x' y' ⊓ trainingLabelsValue T n t xs' ys'))
    have haS : Δ ≤ s =ᴮ bSet.pair x xs := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hbS : Δ ≤ s =ᴮ bSet.pair x' xs' := inf_le_right.trans (inf_le_left.trans inf_le_left)
    obtain ⟨hX,hXs⟩ := bSet.pair_eq_pair_iff.mp (bSet.bv_trans (bSet.bv_symm haS) hbS)
    have haL : Δ ≤ oneLabel T t x y := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have hbL : Δ ≤ oneLabel T t x' y' := inf_le_right.trans (inf_le_right.trans inf_le_left)
    have hY : Δ ≤ y =ᴮ y' := bSet.eq_of_is_func_of_eq
      (le_top.trans (markedCircleLabelGraph_is_func T _))
      (bSet.pair_congr bSet.bv_refl (bSet.pair_congr bSet.bv_refl hX)) haL hbL
    have haT : Δ ≤ trainingLabelsValue T n t xs ys := inf_le_left.trans (inf_le_right.trans inf_le_right)
    have hbT : Δ ≤ trainingLabelsValue T n t xs' ys' := inf_le_right.trans (inf_le_right.trans inf_le_right)
    have hbT' : Δ ≤ trainingLabelsValue T n t xs ys' :=
      bSet.bv_rw' (ϕ := fun x => trainingLabelsValue T n t x ys') hXs
        (h_congr := trainingLabels_ext_train T n t ys') (H_new := hbT)
    exact bSet.bv_trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (bSet.bv_trans (bSet.pair_congr hY (ih haT hbT'))
        (bSet.bv_symm (inf_le_right.trans (inf_le_left.trans inf_le_right))))

private def markedObservationDomain {I : Type} (T : Name I) (n : ℕ) : Name I :=
  bSet.prod (markedCircleTargetCarrier T)
    (bSet.prod (circleTupleCarrier (markedCircleInputCarrier I) n) (markedCircleInputCarrier I))

private def observationProperty {I : Type} (T : Name I) (n : ℕ) (z : Name I) : B I :=
  ⨆ (t : Name I) (s : Name I) (x : Name I) (a : Name I),
    (z =ᴮ bSet.pair (bSet.pair t (bSet.pair s x)) a) ⊓ trainingLabelsValue T n t s a

private theorem observationProperty_ext {I : Type} (T : Name I) (n : ℕ) : bSet.B_ext (observationProperty T n) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const))))

/-- The named observation graph on `(target,(training,test))` returns the
tuple of training labels and is defined on the actual tuple carriers. -/
def markedCircleObservationGraph {I : Type} (T : Name I) (n : ℕ) : Name I :=
  let U := bSet.prod (markedObservationDomain T n) (circleTupleCarrier (markedCircleLabelCarrier I) n)
  bSet.subset.mk (u := U) (fun i => observationProperty T n (U.func i))

private theorem observationProperty_at {I : Type} (T : Name I) (n : ℕ) (t s x a : Name I) :
    observationProperty T n (bSet.pair (bSet.pair t (bSet.pair s x)) a) = trainingLabelsValue T n t s a := by
  apply le_antisymm
  · apply iSup_le
    intro t'
    apply iSup_le
    intro s'
    apply iSup_le
    intro x'
    apply iSup_le
    intro a'
    have hPair := bSet.pair_eq_pair_iff.mp (show
      ((bSet.pair (bSet.pair t (bSet.pair s x)) a =ᴮ bSet.pair (bSet.pair t' (bSet.pair s' x')) a') ⊓
        trainingLabelsValue T n t' s' a') ≤ _ from inf_le_left)
    obtain ⟨ht,hSx⟩ := bSet.pair_eq_pair_iff.mp hPair.1
    have hs := (bSet.pair_eq_pair_iff.mp hSx).1
    have e₁ := bSet.bv_rw' (ϕ := fun v => trainingLabelsValue T n v s' a') ht
      (h_congr := trainingLabels_ext_target T n s' a') (H_new := inf_le_right)
    have e₂ := bSet.bv_rw' (ϕ := fun v => trainingLabelsValue T n t v a') hs
      (h_congr := trainingLabels_ext_train T n t a') (H_new := e₁)
    exact bSet.bv_rw' (ϕ := fun v => trainingLabelsValue T n t s v) hPair.2
      (h_congr := trainingLabels_ext_output T n t s) (H_new := e₂)
  · exact le_iSup_of_le t (le_iSup_of_le s (le_iSup_of_le x (le_iSup_of_le a (le_inf bSet.bv_refl le_rfl))))

theorem markedCircleObservationGraph_total {I : Type} (T : Name I) (n : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (t s x : Name I) {Γ : B I}
    (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T)
    (hs : Γ ≤ s ∈ᴮ circleTupleCarrier (markedCircleInputCarrier I) n)
    (hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier I) :
    Γ ≤ ⨆ a : Name I, (a ∈ᴮ circleTupleCarrier (markedCircleLabelCarrier I) n) ⊓
      (bSet.pair (bSet.pair t (bSet.pair s x)) a ∈ᴮ markedCircleObservationGraph T n) := by
  obtain ⟨a,ha,hLabel⟩ := namedTrainingLabelExists T n hT ht hs
  refine le_iSup_of_le a (le_inf ha ?_)
  rw [markedCircleObservationGraph,A4Borel.comprehension_mem_value _ _ (observationProperty_ext T n),observationProperty_at]
  exact le_inf (bSet.prod_mem (bSet.prod_mem ht (bSet.prod_mem hs hx)) ha) hLabel

theorem markedCircleObservationGraph_unique {I : Type} (T : Name I) (n : ℕ) (t s x a b : Name I) {Γ : B I}
    (ha : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) a ∈ᴮ markedCircleObservationGraph T n)
    (hb : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) b ∈ᴮ markedCircleObservationGraph T n) : Γ ≤ a =ᴮ b := by
  simp only [markedCircleObservationGraph,A4Borel.comprehension_mem_value _ _ (observationProperty_ext T n),
    observationProperty_at] at ha hb
  exact namedTrainingLabels_unique T n (ha.trans inf_le_right) (hb.trans inf_le_right)

private theorem trainingLabelsValue_cons {I : Type} (T : Name I) (n : ℕ) (t x xs y ys : Name I) :
    trainingLabelsValue T (n+1) t (bSet.pair x xs) (bSet.pair y ys) =
      oneLabel T t x y ⊓ trainingLabelsValue T n t xs ys := by
  apply le_antisymm
  · simp only [trainingLabelsValue]
    refine iSup_le fun x' => iSup_le fun xs' => iSup_le fun y' => iSup_le fun ys' => ?_
    let Δ := (((bSet.pair x xs =ᴮ bSet.pair x' xs') ⊓ (bSet.pair y ys =ᴮ bSet.pair y' ys')) ⊓
      (oneLabel T t x' y' ⊓ trainingLabelsValue T n t xs' ys'))
    have hx : Δ ≤ bSet.pair x xs =ᴮ bSet.pair x' xs' := inf_le_left.trans inf_le_left
    have hy : Δ ≤ bSet.pair y ys =ᴮ bSet.pair y' ys' := inf_le_left.trans inf_le_right
    have hX := bSet.pair_eq_pair_iff.mp hx
    have hY := bSet.pair_eq_pair_iff.mp hy
    have hHead : Δ ≤ oneLabel T t x y := bSet.mem_congr
      (bSet.pair_congr (bSet.pair_congr bSet.bv_refl (bSet.pair_congr bSet.bv_refl (bSet.bv_symm hX.1)))
        (bSet.bv_symm hY.1)) bSet.bv_refl (inf_le_right.trans inf_le_left)
    have hTail : Δ ≤ trainingLabelsValue T n t xs' ys' := inf_le_right.trans inf_le_right
    have hTail' := bSet.bv_rw' (ϕ := fun s => trainingLabelsValue T n t s ys') hX.2
      (h_congr := trainingLabels_ext_train T n t ys') (H_new := hTail)
    exact le_inf hHead (bSet.bv_rw' (ϕ := fun a => trainingLabelsValue T n t xs a) hY.2
      (h_congr := trainingLabels_ext_output T n t xs) (H_new := hTail'))
  · exact le_iSup_of_le x (le_iSup_of_le xs (le_iSup_of_le y (le_iSup_of_le ys
      (le_inf (le_inf bSet.bv_refl bSet.bv_refl) le_rfl))))

private theorem trainingLabelsValue_component {I : Type} (T : Name I) (n : ℕ) (t : Name I)
    (f g : Fin n → Name I) {Γ : B I}
    (h : Γ ≤ trainingLabelsValue T n t (circleTupleName n f) (circleTupleName n g)) :
    ∀ i, Γ ≤ oneLabel T t (f i) (g i) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [circleTupleName,circleTupleName,trainingLabelsValue_cons] at h
    exact Fin.cases (h.trans inf_le_left) (ih _ _ (h.trans inf_le_right))

/-- Each record of the actual named observation tuple carries the same
label as an application of the experiment's label function to that input. -/
theorem markedCircleObservationGraph_components {I : Type} (T : Name I) (n : ℕ) (t x : Name I)
    (f g : Fin n → Name I) {Γ : B I}
    (h : Γ ≤ bSet.pair (bSet.pair t (bSet.pair (circleTupleName n f) x)) (circleTupleName n g)
      ∈ᴮ markedCircleObservationGraph T n) :
    ∀ i, Γ ≤ bSet.pair (bSet.pair t (bSet.pair ∅ (f i))) (g i) ∈ᴮ
      markedCircleLabelGraph T (circleTupleCarrier (markedCircleInputCarrier I) 0) := by
  rw [markedCircleObservationGraph,A4Borel.comprehension_mem_value _ _ (observationProperty_ext T n),
    observationProperty_at] at h
  exact trainingLabelsValue_component T n t f g (h.trans inf_le_right)

private theorem trainingLabelsValue_of_components {I : Type} (T : Name I) (n : ℕ) (t : Name I)
    (f g : Fin n → Name I) {Γ : B I} (h : ∀ i, Γ ≤ oneLabel T t (f i) (g i)) :
    Γ ≤ trainingLabelsValue T n t (circleTupleName n f) (circleTupleName n g) := by
  induction n with
  | zero => exact le_inf bSet.bv_refl bSet.bv_refl
  | succ n ih =>
    rw [circleTupleName,circleTupleName,trainingLabelsValue_cons]
    exact le_inf (h 0) (ih _ _ (fun i => h i.succ))

theorem markedCircleObservationGraph_of_components {I : Type} (T : Name I) (n : ℕ) (t x : Name I)
    (f g : Fin n → Name I) {Γ : B I}
    (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T) (hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier I)
    (hf : ∀ i, Γ ≤ f i ∈ᴮ markedCircleInputCarrier I) (hg : ∀ i, Γ ≤ g i ∈ᴮ markedCircleLabelCarrier I)
    (h : ∀ i, Γ ≤ bSet.pair (bSet.pair t (bSet.pair ∅ (f i))) (g i) ∈ᴮ
      markedCircleLabelGraph T (circleTupleCarrier (markedCircleInputCarrier I) 0)) :
    Γ ≤ bSet.pair (bSet.pair t (bSet.pair (circleTupleName n f) x)) (circleTupleName n g)
      ∈ᴮ markedCircleObservationGraph T n := by
  rw [markedCircleObservationGraph,A4Borel.comprehension_mem_value _ _ (observationProperty_ext T n),observationProperty_at]
  exact le_inf (bSet.prod_mem (bSet.prod_mem ht (bSet.prod_mem (circleTupleName_mem _ n f hf) hx))
    (circleTupleName_mem _ n g hg)) (trainingLabelsValue_of_components T n t f g h)

/-- Training observations are unchanged when only the test point changes. -/
theorem markedCircleObservationGraph_changeTest {I : Type} (T : Name I) (n : ℕ) (t s x a y : Name I) {Γ : B I}
    (h : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) a ∈ᴮ markedCircleObservationGraph T n)
    (hy : Γ ≤ y ∈ᴮ markedCircleInputCarrier I) :
    Γ ≤ bSet.pair (bSet.pair t (bSet.pair s y)) a ∈ᴮ markedCircleObservationGraph T n := by
  simp only [markedCircleObservationGraph,A4Borel.comprehension_mem_value _ _ (observationProperty_ext T n),
    observationProperty_at] at h ⊢
  obtain ⟨hDom,ha⟩ := bSet.mem_prod_iff.mp (h.trans inf_le_left)
  obtain ⟨ht,hsx⟩ := bSet.mem_prod_iff.mp hDom
  have hs := bSet.mem_left_of_prod_mem hsx
  exact le_inf (bSet.prod_mem (bSet.prod_mem ht (bSet.prod_mem hs hy)) ha) (h.trans inf_le_right)

#print axioms markedCircleObservationGraph_total
#print axioms markedCircleObservationGraph_unique
#print axioms markedCircleObservationGraph_components

end A4MarkedCircle
