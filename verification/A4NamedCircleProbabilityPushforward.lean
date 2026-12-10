import A4NamedCircleProbabilityNames
import A4CompletedBinaryProbability

/-! The common pushforward construction used by the one-draw and IID
marked-circle experiments. -/

open LeanPapers.DirectSums.Risk A4Probability A4RationalCovers
open Set MeasureTheory Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
abbrev BinaryReading (I : Type) := {f : (I → ℕ → Bool) → ℕ → Bool // Measurable f}

def binaryReadingName {I : Type} (F : BinaryReading I) : Name I := measurableBinaryName F.val F.property

/-- The decoder graph includes an edge for every measurable binary reading. -/
def binaryReadingDecodeGraph {I : Type} (out : BinaryReading I → Name I) : Name I :=
  bSet.check'' (fun F : BinaryReading I => bSet.pair (binaryReadingName F) (out F))

theorem binaryReadingDecodeGraph_mem {I : Type} (out : BinaryReading I → Name I) (F : BinaryReading I) :
    (⊤ : Algebra I) ≤ bSet.pair (binaryReadingName F) (out F) ∈ᴮ binaryReadingDecodeGraph out :=
  bSet.mem_mk' (binaryReadingDecodeGraph out) F

private theorem decodeGraph_mem_value {I : Type} (out : BinaryReading I → Name I) (x y : Name I) :
    (bSet.pair x y ∈ᴮ binaryReadingDecodeGraph out) =
      ⨆ F : BinaryReading I, bSet.pair x y =ᴮ bSet.pair (binaryReadingName F) (out F) := by
  rw [bSet.mem_unfold]
  change (⨆ F : BinaryReading I, (⊤ : Algebra I) ⊓
    (bSet.pair x y =ᴮ bSet.pair (binaryReadingName F) (out F))) = _
  simp only [top_inf_eq]

private theorem decodeGraph_single_valued {I : Type} (out : BinaryReading I → Name I) (x y p q : Name I)
    (hCong : ∀ F H : BinaryReading I, (binaryReadingName F =ᴮ binaryReadingName H) ≤ out F =ᴮ out H) :
    ((bSet.pair x p ∈ᴮ binaryReadingDecodeGraph out) ⊓ (bSet.pair y q ∈ᴮ binaryReadingDecodeGraph out)) ⊓
      (x =ᴮ y) ≤ p =ᴮ q := by
  simp only [decodeGraph_mem_value]
  rw [iSup_inf_iSup,iSup_inf_eq]
  apply iSup_le
  rintro ⟨F,H⟩
  have hLeft := bSet.pair_eq_pair_iff.mp (inf_le_left.trans inf_le_left :
    ((bSet.pair x p =ᴮ bSet.pair (binaryReadingName F) (out F)) ⊓
      (bSet.pair y q =ᴮ bSet.pair (binaryReadingName H) (out H))) ⊓ (x =ᴮ y) ≤
        (bSet.pair x p =ᴮ bSet.pair (binaryReadingName F) (out F)))
  have hRight := bSet.pair_eq_pair_iff.mp (inf_le_left.trans inf_le_right :
    ((bSet.pair x p =ᴮ bSet.pair (binaryReadingName F) (out F)) ⊓
      (bSet.pair y q =ᴮ bSet.pair (binaryReadingName H) (out H))) ⊓ (x =ᴮ y) ≤
        (bSet.pair y q =ᴮ bSet.pair (binaryReadingName H) (out H)))
  have hs := bSet.bv_trans (bSet.bv_symm hLeft.1) (bSet.bv_trans inf_le_right hRight.1)
  exact bSet.bv_trans hLeft.2 (bSet.bv_trans (hs.trans (hCong F H)) (bSet.bv_symm hRight.2))

/-- A reading-independent point decoder into the target gives an actual
typed function from the internal binary carrier. -/
theorem binaryReadingDecodeGraph_is_function {I : Type} (out : BinaryReading I → Name I) (target : Name I)
    (hMem : ∀ F, (⊤ : Algebra I) ≤ out F ∈ᴮ target)
    (hCong : ∀ F H : BinaryReading I, (binaryReadingName F =ᴮ binaryReadingName H) ≤ out F =ᴮ out H) :
    (⊤ : Algebra I) ≤ bSet.is_function (binaryCarrier I) target (binaryReadingDecodeGraph out) := by
  refine le_inf (le_inf ?_ ?_) ?_
  · refine le_iInf fun x => le_iInf fun y => le_iInf fun p => le_iInf fun q => ?_
    rw [← deduction,top_inf_eq,← deduction]
    exact decodeGraph_single_valued out x y p q hCong
  · apply le_iInf
    intro x
    rw [← deduction,top_inf_eq]
    obtain ⟨f,hf,hx⟩ := binaryName_measurable_representation x le_rfl
    let F : BinaryReading I := ⟨f,hf⟩
    refine le_iSup_of_le (out F) (le_inf (le_top.trans (hMem F)) ?_)
    exact bSet.mem_congr (bSet.pair_congr (bSet.bv_symm hx) bSet.bv_refl) bSet.bv_refl
      (le_top.trans (binaryReadingDecodeGraph_mem out F))
  · rw [bSet.subset_unfold]
    apply le_iInf
    intro F
    rw [← deduction,top_inf_eq]
    change (⊤ : Algebra I) ≤ bSet.pair (binaryReadingName F) (out F) ∈ᴮ _
    exact bSet.prod_mem (measuredBinaryPoint_mem_carrier _ _) (hMem F)

/-- The sample event obtained by pulling back a named target event. -/
def binaryDecoderPreimage {I : Type} (decoder T : Name I) : Name I := bSet.preimage (binaryCarrier I) T decoder

theorem binaryDecoderPreimage_mem {I : Type} (decoder T x : Name I) :
    (x ∈ᴮ binaryDecoderPreimage decoder T) = (x ∈ᴮ binaryCarrier I) ⊓ ⨆ y : Name I,
      (y ∈ᴮ T) ⊓ (bSet.pair x y ∈ᴮ decoder) := by
  let P (u : Name I) := ⨆ y : Name I, (y ∈ᴮ T) ⊓ (bSet.pair u y ∈ᴮ decoder)
  have hP : bSet.B_ext P := bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_left)
  exact A4Borel.comprehension_mem_value (binaryCarrier I) P hP x

theorem binaryDecoderPreimage_mem_of_output {I : Type} {decoder z y : Name I} (T : Name I)
    (hz : (⊤ : Algebra I) ≤ z ∈ᴮ binaryCarrier I)
    (hy : (⊤ : Algebra I) ≤ bSet.pair z y ∈ᴮ decoder)
    (hFn : (⊤ : Algebra I) ≤ bSet.is_func decoder) :
    (z ∈ᴮ binaryDecoderPreimage decoder T) = (y ∈ᴮ T) := by
  rw [binaryDecoderPreimage_mem]
  apply le_antisymm
  · refine inf_le_right.trans (iSup_le fun w => ?_)
    have hEq : (w ∈ᴮ T) ⊓ (bSet.pair z w ∈ᴮ decoder) ≤ w =ᴮ y :=
      bSet.eq_of_is_func_of_eq (le_top.trans hFn) bSet.bv_refl inf_le_right (le_top.trans hy)
    exact bSet.bv_rw'' hEq inf_le_left bSet.B_ext_mem_left
  · exact le_inf (le_top.trans hz) (le_iSup_of_le y (le_inf le_rfl (le_top.trans hy)))

private theorem binaryDecoderPreimage_mem_ext {I : Type} (decoder x : Name I) :
    bSet.B_ext (fun T => x ∈ᴮ binaryDecoderPreimage decoder T) := by
  simp_rw [binaryDecoderPreimage_mem]
  exact bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_mem_right bSet.B_ext_const))

theorem binaryDecoderPreimage_congr {I : Type} (decoder : Name I) {Γ : Algebra I} {S T : Name I}
    (h : Γ ≤ S =ᴮ T) : Γ ≤ binaryDecoderPreimage decoder S =ᴮ binaryDecoderPreimage decoder T := by
  refine (le_inf ?_ ?_).trans (bSet.eq_of_subset_subset _ _)
  · rw [bSet.subset_unfold']
    refine le_iInf fun x => ?_
    rw [← deduction]
    exact (le_inf (inf_le_left.trans h) inf_le_right).trans (binaryDecoderPreimage_mem_ext decoder x S T)
  · rw [bSet.subset_unfold']
    refine le_iInf fun x => ?_
    rw [← deduction]
    exact (le_inf (inf_le_left.trans (bSet.bv_symm h)) inf_le_right).trans (binaryDecoderPreimage_mem_ext decoder x T S)

/-- Measurability for the pushed-forward law is completed measurability
of the pullback on the binary sample space. -/
def binaryPushforwardCompletedFamily {I : Type} (target decoder : Name I) : Name I :=
  let P := bSet.bv_powerset target
  bSet.subset.mk (u := P) (fun i => binaryDecoderPreimage decoder (P.func i) ∈ᴮ binaryCompletedFamily I)

theorem binaryPushforwardCompletedFamily_mem {I : Type} (target decoder T : Name I) :
    (T ∈ᴮ binaryPushforwardCompletedFamily target decoder) = (T ⊆ᴮ target) ⊓
      (binaryDecoderPreimage decoder T ∈ᴮ binaryCompletedFamily I) := by
  have hExt : bSet.B_ext (fun S : Name I => binaryDecoderPreimage decoder S ∈ᴮ binaryCompletedFamily I) :=
    bSet.B_ext_term _ _ bSet.B_ext_mem_left (fun h => binaryDecoderPreimage_congr decoder h)
  unfold binaryPushforwardCompletedFamily
  rw [A4Borel.comprehension_mem_value _ _ hExt]
  have he : (T ∈ᴮ bSet.bv_powerset target) = (T ⊆ᴮ target) :=
    le_antisymm (bSet.bv_powerset_spec.mpr le_rfl) (bSet.bv_powerset_spec.mp le_rfl)
  rw [he]

/-- The completed pushforward null family consists of target subsets whose
binary preimages have a valid cylinder null code. -/
def binaryPushforwardNullFamily {I : Type} (target decoder : Name I) : Name I :=
  let P := bSet.bv_powerset target
  bSet.subset.mk (u := P) (fun i => randomCodedNull (binaryDecoderPreimage decoder (P.func i)))

theorem binaryPushforwardNullFamily_mem {I : Type} (target decoder T : Name I) :
    (T ∈ᴮ binaryPushforwardNullFamily target decoder) = (T ⊆ᴮ target) ⊓
      randomCodedNull (binaryDecoderPreimage decoder T) := by
  have hExt : bSet.B_ext (fun S : Name I => randomCodedNull (binaryDecoderPreimage decoder S)) :=
    bSet.B_ext_term _ _ randomCodedNull_ext (fun h => binaryDecoderPreimage_congr decoder h)
  unfold binaryPushforwardNullFamily
  rw [A4Borel.comprehension_mem_value _ _ hExt]
  have he : (T ∈ᴮ bSet.bv_powerset target) = (T ⊆ᴮ target) :=
    le_antisymm (bSet.bv_powerset_spec.mpr le_rfl) (bSet.bv_powerset_spec.mp le_rfl)
  rw [he]

private def preimagePairValue {I : Type} (decoder u : Name I) : Algebra I :=
  ⨆ S : Name I, ⨆ p : Name I, (u =ᴮ bSet.pair S p) ⊓
    (bSet.pair (binaryDecoderPreimage decoder S) p ∈ᴮ completedBinaryProbabilityGraph I)

private theorem preimagePairValue_ext {I : Type} (decoder : Name I) : bSet.B_ext (preimagePairValue decoder) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const))

private theorem preimagePairValue_pair {I : Type} (decoder S p : Name I) :
    preimagePairValue decoder (bSet.pair S p) =
      (bSet.pair (binaryDecoderPreimage decoder S) p ∈ᴮ completedBinaryProbabilityGraph I) := by
  apply le_antisymm
  · apply iSup_le
    intro T
    apply iSup_le
    intro q
    have h := bSet.pair_eq_pair_iff.mp (inf_le_left :
      (bSet.pair S p =ᴮ bSet.pair T q) ⊓ (bSet.pair (binaryDecoderPreimage decoder T) q ∈ᴮ completedBinaryProbabilityGraph I) ≤
        (bSet.pair S p =ᴮ bSet.pair T q))
    exact bSet.mem_congr (bSet.pair_congr (binaryDecoderPreimage_congr decoder (bSet.bv_symm h.1)) (bSet.bv_symm h.2))
      bSet.bv_refl inf_le_right
  · exact le_iSup_of_le S (le_iSup_of_le p (le_inf bSet.bv_refl le_rfl))

/-- Typed graph of the pushforward of the completed fair binary probability. -/
def binaryPushforwardCompletedProbabilityGraph {I : Type} (target decoder : Name I) : Name I :=
  let P := bSet.prod (binaryPushforwardCompletedFamily target decoder) (dedekindCutSpace I)
  bSet.subset.mk (u := P) (fun i => preimagePairValue decoder (P.func i))

theorem binaryPushforwardCompletedProbabilityGraph_pair {I : Type} (target decoder S p : Name I) :
    (bSet.pair S p ∈ᴮ binaryPushforwardCompletedProbabilityGraph target decoder) =
      (bSet.pair S p ∈ᴮ bSet.prod (binaryPushforwardCompletedFamily target decoder) (dedekindCutSpace I)) ⊓
        (bSet.pair (binaryDecoderPreimage decoder S) p ∈ᴮ completedBinaryProbabilityGraph I) := by
  unfold binaryPushforwardCompletedProbabilityGraph
  rw [A4Borel.comprehension_mem_value _ _ (preimagePairValue_ext decoder),preimagePairValue_pair]

private theorem binaryPushforwardProbabilityGraph_unique {I : Type} (target decoder : Name I) {Γ : Algebra I} {S T p q : Name I}
    (hS : Γ ≤ bSet.pair S p ∈ᴮ binaryPushforwardCompletedProbabilityGraph target decoder)
    (hT : Γ ≤ bSet.pair T q ∈ᴮ binaryPushforwardCompletedProbabilityGraph target decoder)
    (hEq : Γ ≤ S =ᴮ T) : Γ ≤ p =ᴮ q := by
  have hF : (⊤ : Algebra I) ≤ bSet.is_func (completedBinaryProbabilityGraph I) :=
    (completedBinaryProbabilityGraph_is_function I).trans (inf_le_left.trans inf_le_left)
  exact bSet.eq_of_is_func_of_eq (le_top.trans hF) (binaryDecoderPreimage_congr decoder hEq)
    (hS.trans ((binaryPushforwardCompletedProbabilityGraph_pair target decoder S p).le.trans inf_le_right))
    (hT.trans ((binaryPushforwardCompletedProbabilityGraph_pair target decoder T q).le.trans inf_le_right))

set_option maxHeartbeats 700000 in
theorem binaryPushforwardCompletedProbabilityGraph_is_function {I : Type} (target decoder : Name I) :
    (⊤ : Algebra I) ≤ bSet.is_function (binaryPushforwardCompletedFamily target decoder) (dedekindCutSpace I)
      (binaryPushforwardCompletedProbabilityGraph target decoder) := by
  refine le_inf (le_inf ?_ ?_) bSet.subset.mk_subset
  · refine le_iInf fun S => le_iInf fun T => le_iInf fun p => le_iInf fun q => ?_
    rw [← deduction,top_inf_eq,← deduction]
    exact binaryPushforwardProbabilityGraph_unique target decoder (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) inf_le_right
  · apply le_iInf
    intro S
    rw [← deduction,top_inf_eq]
    let Γ := (S ∈ᴮ binaryPushforwardCompletedFamily target decoder)
    have hPre : Γ ≤ binaryDecoderPreimage decoder S ∈ᴮ binaryCompletedFamily I :=
      (binaryPushforwardCompletedFamily_mem target decoder S).le.trans inf_le_right
    have hTotal := (completedBinaryProbabilityGraph_is_function I).trans (inf_le_left.trans inf_le_right)
    have hValue : Γ ≤ ⨆ p : Name I, (p ∈ᴮ dedekindCutSpace I) ⊓
        (bSet.pair (binaryDecoderPreimage decoder S) p ∈ᴮ completedBinaryProbabilityGraph I) :=
      (le_inf (le_top.trans (hTotal.trans (iInf_le _ (binaryDecoderPreimage decoder S)))) hPre).trans bv_imp_elim
    refine (le_inf le_rfl hValue).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro p
    apply le_iSup_of_le p
    refine le_inf (inf_le_right.trans inf_le_left) ?_
    rw [binaryPushforwardCompletedProbabilityGraph_pair]
    exact le_inf (bSet.prod_mem inf_le_left (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_right)

#print axioms binaryReadingDecodeGraph_is_function
#print axioms binaryPushforwardCompletedProbabilityGraph_is_function

end A4MarkedCircle
