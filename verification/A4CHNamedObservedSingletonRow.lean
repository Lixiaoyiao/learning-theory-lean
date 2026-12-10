import A4CHNamedTrainingObservation
import A4CHNamedJointLabelFibres
import A4CHNamedScoreSup

/-! Observing a fixed finite transcript is a Borel rectangle. Its
training side is the intersection of the coordinate label-fibre events. -/

open A4Borel A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def finiteTranscriptIntersection (n : ℕ) (S : bSet B) (P : Fin n → bSet B) : bSet B :=
  bSet.subset.mk (u := S) (fun i => ⨅ j, S.func i ∈ᴮ P j)

private theorem finiteTranscriptIntersection_mem (n : ℕ) (S : bSet B) (P : Fin n → bSet B) (s : bSet B) :
    (s ∈ᴮ finiteTranscriptIntersection n S P) = (s ∈ᴮ S) ⊓ ⨅ j, s ∈ᴮ P j :=
  comprehension_mem_value S _ (bSet.B_ext_iInf (h := fun _ => bSet.B_ext_mem_left)) s

private theorem finiteTranscriptIntersection_sigma {D : B} (n : ℕ) {S σ : bSet B} (P : Fin n → bSet B)
    (hσ : D ≤ sigmaFamilyValue S σ) (hP : ∀ i, D ≤ P i ∈ᴮ σ) :
    D ≤ finiteTranscriptIntersection n S P ∈ᴮ σ := by
  let Q := namedRelativeComplement S (namedIndexedUnion (fun i => namedRelativeComplement S (P i)))
  have he : D ≤ finiteTranscriptIntersection n S P =ᴮ Q := by
    apply namedEvent_eq_of_mem
    intro s
    unfold Q
    simp only [finiteTranscriptIntersection_mem,namedRelativeComplement_mem,namedIndexedUnion_mem,
      ← inf_iSup_eq',compl_inf,compl_iSup,compl_compl]
    rw [inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl
    (namedRelativeComplement_sigma hσ (namedCountableUnion_sigma _ hσ
      (fun i => namedRelativeComplement_sigma hσ (hP i))))

private def namedTrainingTranscriptFibre (n : ℕ) (X f : bSet B) (labels : Fin n → bSet B) : bSet B :=
  finiteTranscriptIntersection n (namedIidTrainingTuple X n)
    (fun i => namedTrainingCoordinatePreimage (namedIidTrainingTuple X n) (namedLabelFiber X f (labels i)) i.val)

private theorem local_mem_congr {D : B} {s u P : bSet B} (h : D ≤ s =ᴮ u) :
    D ⊓ (s ∈ᴮ P) = D ⊓ (u ∈ᴮ P) :=
  le_antisymm (le_inf inf_le_left (bSet.mem_congr (inf_le_left.trans h) bSet.bv_refl inf_le_right))
    (le_inf inf_le_left (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans h)) bSet.bv_refl inf_le_right))

set_option maxHeartbeats 1200000 in
private theorem namedTrainingTranscriptFibre_at {D : B} (n : ℕ) (X f s : bSet B)
    (inputs labels : Fin n → bSet B)
    (hs : D ≤ s ∈ᴮ namedIidTrainingTuple X n) (he : D ≤ s =ᴮ namedTrainingArrayGraph inputs)
    (hInput : ∀ i, D ≤ inputs i ∈ᴮ X) :
    D ⊓ (s ∈ᴮ namedTrainingTranscriptFibre n X f labels) =
      D ⊓ ⨅ i, bSet.pair (inputs i) (labels i) ∈ᴮ f := by
  rw [local_mem_congr he]
  unfold namedTrainingTranscriptFibre
  rw [finiteTranscriptIntersection_mem,← inf_assoc,inf_eq_left.mpr (bSet.mem_congr he bSet.bv_refl hs)]
  apply inf_iInf_of_local_eq
  intro i
  rw [namedTrainingCoordinatePreimage_mem_array,namedLabelFiber_mem,
    ← inf_assoc,inf_eq_left.mpr (bSet.mem_congr he bSet.bv_refl hs),
    ← inf_assoc,inf_eq_left.mpr (hInput i)]

set_option maxHeartbeats 1550000 in
private theorem namedTrainingObservationGraph_lookup_fibre {D : B} (n : ℕ) (T X Y f s : bSet B)
    (labels : Fin n → bSet B) (hT : D ≤ T ⊆ᴮ bSet.functions X Y)
    (hf : D ≤ f ∈ᴮ T) (hs : D ≤ s ∈ᴮ namedIidTrainingTuple X n)
    (hLabels : ∀ i, D ≤ labels i ∈ᴮ Y) :
    D ⊓ (bSet.pair (bSet.pair f s) (namedTrainingArrayGraph labels) ∈ᴮ namedTrainingObservationGraph n T X Y) =
      D ⊓ (s ∈ᴮ namedTrainingTranscriptFibre n X f labels) := by
  obtain ⟨inputs,hInput,hEq⟩ := namedTrainingArrayGraph_exists hs
  rw [namedTrainingTranscriptFibre_at n X f s inputs labels hs hEq hInput]
  apply le_antisymm
  · let D' := D ⊓ (bSet.pair (bSet.pair f s) (namedTrainingArrayGraph labels) ∈ᴮ namedTrainingObservationGraph n T X Y)
    have hF : D ≤ bSet.is_function X Y f := bSet.mem_functions_iff.mp (bSet.mem_of_mem_subset hT hf)
    choose v hv hValue using fun i => namedFunction_value_exists hF (hInput i)
    have hTrain := namedTrainingObservationGraph_evaluates n T X Y f s inputs v hf hs hEq hv hValue
    have hObsFun := (namedTrainingObservationGraph_is_function n T X Y hT).trans (inf_le_left.trans inf_le_left)
    have hOutput : D' ≤ namedTrainingArrayGraph v =ᴮ namedTrainingArrayGraph labels :=
      bSet.eq_of_is_func_of_eq (inf_le_left.trans hObsFun) bSet.bv_refl (inf_le_left.trans hTrain) inf_le_right
    exact le_inf inf_le_left (le_iInf fun i =>
      bSet.mem_congr (bSet.pair_congr bSet.bv_refl (hOutput.trans (namedTrainingArrayGraph_component_eq v labels i)))
        bSet.bv_refl (inf_le_left.trans (hValue i)))
  · exact le_inf inf_le_left
      (namedTrainingObservationGraph_evaluates n T X Y f s inputs labels
        (inf_le_left.trans hf) (inf_le_left.trans hs) (inf_le_left.trans hEq)
        (fun i => inf_le_left.trans (hLabels i)) (fun i => inf_le_right.trans (iInf_le _ i)))

set_option maxHeartbeats 1650000 in
private theorem namedJointObservationSingleton_eq_rectangle {D : B} (n : ℕ) (T X Y f a : bSet B)
    (labels : Fin n → bSet B) (hT : D ≤ T ⊆ᴮ bSet.functions X Y) (hf : D ≤ f ∈ᴮ T)
    (hEq : D ≤ a =ᴮ namedTrainingArrayGraph labels) (hLabels : ∀ i, D ≤ labels i ∈ᴮ Y) :
    D ≤ namedGraphPreimage (bSet.prod (namedIidTrainingTuple X n) X) (namedJointObservationGraph n T X Y) f {a} =ᴮ
      bSet.prod (namedTrainingTranscriptFibre n X f labels) X := by
  let S := namedIidTrainingTuple X n
  let Z := bSet.prod S X
  let P := namedGraphPreimage Z (namedJointObservationGraph n T X Y) f {a}
  let F := namedTrainingTranscriptFibre n X f labels
  let Q := bSet.prod F X
  have hP : D ≤ P ⊆ᴮ Z := bSet.subset.mk_subset
  have hF : D ≤ F ⊆ᴮ S := bSet.subset.mk_subset
  have hQ : D ≤ Q ⊆ᴮ Z := bSet.prod_subset hF bSet.subset_self
  have hAt (s x : bSet B) :
      let K := (D ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)
      K ⊓ (bSet.pair s x ∈ᴮ P) = K ⊓ (bSet.pair s x ∈ᴮ Q) := by
    let K := (D ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)
    have hD : K ≤ D := inf_le_left.trans inf_le_left
    have hs : K ≤ s ∈ᴮ S := inf_le_left.trans inf_le_right
    have hx : K ≤ x ∈ᴮ X := inf_le_right
    have hz : K ≤ bSet.pair s x ∈ᴮ Z := bSet.prod_mem hs hx
    have hK : K ≤ bSet.pair f (bSet.pair s x) ∈ᴮ bSet.prod T Z := bSet.prod_mem (hD.trans hf) hz
    have hVa : K ≤ namedTrainingArrayGraph labels ∈ᴮ namedIidTrainingTuple Y n :=
      namedTrainingArrayGraph_typed labels (fun i => hD.trans (hLabels i))
    have hProd : (bSet.pair s x ∈ᴮ Q) = (s ∈ᴮ F) ⊓ (x ∈ᴮ X) :=
      le_antisymm (le_inf (bSet.mem_left_of_prod_mem le_rfl) (bSet.mem_right_of_prod_mem le_rfl))
        (bSet.prod_mem inf_le_left inf_le_right)
    have hObsEq :
        K ⊓ (bSet.pair (bSet.pair f (bSet.pair s x)) a ∈ᴮ namedJointObservationGraph n T X Y) =
        K ⊓ (bSet.pair (bSet.pair f (bSet.pair s x)) (namedTrainingArrayGraph labels) ∈ᴮ namedJointObservationGraph n T X Y) :=
      local_mem_congr (bSet.pair_congr bSet.bv_refl (hD.trans hEq))
    change K ⊓ (bSet.pair s x ∈ᴮ P) = K ⊓ (bSet.pair s x ∈ᴮ Q)
    rw [show P = namedGraphPreimage Z (namedJointObservationGraph n T X Y) f {a} from rfl,
      namedGraphPreimage_singleton_mem,← inf_assoc,inf_eq_left.mpr hz,hObsEq,
      namedJointObservationGraph,namedJointReadoutGraph_lookup,← inf_assoc,inf_eq_left.mpr (le_inf hK hVa)]
    simp only [if_true]
    rw [namedTrainingObservationGraph_lookup_fibre n T X Y f s labels (hD.trans hT) (hD.trans hf) hs (fun i => hD.trans (hLabels i)),
      hProd,← inf_assoc,inf_eq_left.mpr (inf_le_left.trans hx)]
  have step {U V : bSet B} (hU : D ≤ U ⊆ᴮ Z)
      (hPair : ∀ s x : bSet B, let K := (D ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)
        K ⊓ (bSet.pair s x ∈ᴮ U) = K ⊓ (bSet.pair s x ∈ᴮ V)) : D ≤ U ⊆ᴮ V := by
    apply namedEvent_subset_of_mem
    intro z
    let K := D ⊓ (z ∈ᴮ U)
    obtain ⟨s,hs,x,hx,he⟩ := bSet.mem_prod_iff₂.mp (bSet.mem_of_mem_subset (inf_le_left.trans hU)
      (inf_le_right : K ≤ z ∈ᴮ U))
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl
      (((le_inf (le_inf (le_inf inf_le_left hs) hx) (bSet.mem_congr he bSet.bv_refl inf_le_right)).trans_eq
        (hPair s x)).trans inf_le_right)
  exact bSet.subset_ext (step hP hAt) (step hQ (fun s x => (hAt s x).symm))

set_option maxHeartbeats 1200000 in
/-- The full joint observation-singleton preimage is Borel under the
genuine coordinate-cylinder and singleton label-fibre measurability. -/
theorem namedJointObservationSingleton_measurable {G : B} (n : ℕ)
    (T X Y f a testBorel trainComplete sourceBorel : bSet B)
    (hT : G ≤ T ⊆ᴮ bSet.functions X Y) (hf : G ≤ f ∈ᴮ T)
    (hTrain : G ≤ sigmaFamilyValue (namedIidTrainingTuple X n) trainComplete)
    (hTest : G ≤ sigmaFamilyValue X testBorel)
    (hCoordinate : ∀ j : Fin n, G ≤ ⨅ C : bSet B, (C ∈ᴮ sourceBorel) ⟹
      (namedTrainingCoordinatePreimage (namedIidTrainingTuple X n) C j.val ∈ᴮ trainComplete))
    (hLabel : ∀ y : bSet B, G ⊓ (y ∈ᴮ Y) ≤ namedLabelFiber X f y ∈ᴮ sourceBorel) :
    G ⊓ (a ∈ᴮ namedIidTrainingTuple Y n) ≤ namedGraphPreimage
      (bSet.prod (namedIidTrainingTuple X n) X) (namedJointObservationGraph n T X Y) f {a} ∈ᴮ
        namedProductBorel (namedIidTrainingTuple X n) X trainComplete testBorel := by
  let D := G ⊓ (a ∈ᴮ namedIidTrainingTuple Y n)
  have hD : D ≤ G := inf_le_left
  obtain ⟨v,hv,he⟩ := namedTrainingArrayGraph_exists (inf_le_right : D ≤ a ∈ᴮ namedIidTrainingTuple Y n)
  have hEq := namedJointObservationSingleton_eq_rectangle n T X Y f a v (hD.trans hT) (hD.trans hf) he hv
  have hF : D ≤ namedTrainingTranscriptFibre n X f v ∈ᴮ trainComplete := by
    unfold namedTrainingTranscriptFibre
    exact finiteTranscriptIntersection_sigma n _ (hD.trans hTrain) (fun i =>
      (le_inf (hD.trans ((hCoordinate i).trans (iInf_le _ (namedLabelFiber X f (v i)))))
        ((le_inf hD (hv i)).trans (hLabel (v i)))).trans bv_imp_elim)
  have hRect := namedProductBorel_rectangle_measurable (hD.trans hTrain) (hD.trans hTest) hF
    (sigmaFamilyValue_ambient (hD.trans hTest))
  exact bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl hRect

set_option maxHeartbeats 1100000 in
/-- The literal observed row consumed by the countable-transcript
learner is measurable for the actual training-observation graph. -/
theorem namedTranscriptObservedRow_measurable_of_trainingObservation {G : B}
    (n : ℕ) (d : ModelRiskCutNames B) (X Y f a sourceBorel : bSet B)
    (hTraining : d.training = namedIidTrainingTuple X n) (hTesting : d.testing = X)
    (hOutput : d.obsCarrier = namedIidTrainingTuple Y n)
    (hObs : d.obsGraph = namedJointObservationGraph n d.targets X Y)
    (hT : G ≤ d.targets ⊆ᴮ bSet.functions X Y) (hf : G ≤ f ∈ᴮ d.targets)
    (hTrain : G ≤ sigmaFamilyValue d.training d.trainComplete)
    (hTest : G ≤ sigmaFamilyValue d.testing d.testComplete)
    (hCoordinate : ∀ j : Fin n, G ≤ ⨅ C : bSet B, (C ∈ᴮ sourceBorel) ⟹
      (namedTrainingCoordinatePreimage (namedIidTrainingTuple X n) C j.val ∈ᴮ d.trainComplete))
    (hLabel : ∀ y : bSet B, G ⊓ (y ∈ᴮ Y) ≤ namedLabelFiber X f y ∈ᴮ sourceBorel) :
    G ⊓ (a ∈ᴮ d.obsCarrier) ≤ namedTranscriptObservedRow d f a (transcriptJoint d) ∈ᴮ
      namedProductBorel d.training d.testing d.trainComplete d.testComplete := by
  have h : G ⊓ (a ∈ᴮ d.obsCarrier) ≤ namedGraphPreimage (transcriptJoint d) d.obsGraph f {a} ∈ᴮ
      namedProductBorel d.training d.testing d.trainComplete d.testComplete := by
    unfold transcriptJoint
    rw [hOutput,hTraining,hTesting,hObs]
    exact namedJointObservationSingleton_measurable n d.targets X Y f a d.testComplete d.trainComplete
      sourceBorel hT hf (hTraining ▸ hTrain) (hTesting ▸ hTest) hCoordinate hLabel
  have he : (⊤ : B) ≤ namedGraphPreimage (transcriptJoint d) d.obsGraph f {a} =ᴮ
      namedTranscriptObservedRow d f a (transcriptJoint d) := by
    apply namedEvent_eq_of_mem
    intro z
    rw [namedGraphPreimage_singleton_mem,namedTranscriptObservedRow_mem,← inf_assoc (z ∈ᴮ transcriptJoint d), inf_idem]
  exact bSet.mem_congr (le_top.trans he) bSet.bv_refl h

#print axioms namedJointObservationSingleton_measurable
#print axioms namedTranscriptObservedRow_measurable_of_trainingObservation

end A4CH
