import A4BinaryBorelProbability
import A4CompletedSections
import A4CodedNullSigmaIdeal
import A4DedekindCountableNull

/-! A typed probability graph on the actual completion of the internal fair
binary Borel probability space. -/

open LeanPapers.DirectSums.Risk A4CompletedSections A4CodedNull A4RationalCovers
open Set Lattice MeasureTheory
open scoped bSet Flypitch Classical symmDiff

noncomputable section

namespace A4Probability

private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- The family's members are the internal subsets covered by valid cylinder
null codes. -/
def binaryCodedNullFamily (I : Type) : Name I :=
  let P := bSet.bv_powerset (binaryCarrier I)
  bSet.subset.mk (u := P) (fun i => randomCodedNull (P.func i))

theorem binaryCodedNullFamily_mem {I : Type} (T : Name I) :
    (T ∈ᴮ binaryCodedNullFamily I) = (T ⊆ᴮ binaryCarrier I) ⊓ randomCodedNull T := by
  unfold binaryCodedNullFamily
  rw [A4Borel.comprehension_mem_value _ _ randomCodedNull_ext]
  have h : (T ∈ᴮ bSet.bv_powerset (binaryCarrier I)) = (T ⊆ᴮ binaryCarrier I) :=
    le_antisymm (bSet.bv_powerset_spec.mpr le_rfl) (bSet.bv_powerset_spec.mp le_rfl)
  rw [h]

/-- The internal completed measurable family, with the paper's actual null
codes as exceptional sets. -/
def binaryCompletedFamily (I : Type) : Name I :=
  completedTestFamily (binaryCarrier I) (binaryBorel I) (binaryCodedNullFamily I)

private def agreesOff {I : Type} (S B N : Name I) : Algebra I :=
  ⨅ y : Name I, (y ∈ᴮ binaryCarrier I) ⟹ ((y ∈ᴮ N)ᶜ ⟹ bihimp (y ∈ᴮ S) (y ∈ᴮ B))

private theorem agreesOff_ext_left {I : Type} (B N : Name I) : bSet.B_ext (fun S => agreesOff S B N) := by
  unfold agreesOff
  apply bSet.B_ext_iInf
  intro y
  apply bSet.B_ext_imp (h₁ := bSet.B_ext_const)
  apply bSet.B_ext_imp (h₁ := bSet.B_ext_const)
  have he (x : Name I) : bihimp (y ∈ᴮ x) (y ∈ᴮ B) =
      ((y ∈ᴮ B) ⟹ (y ∈ᴮ x)) ⊓ ((y ∈ᴮ x) ⟹ (y ∈ᴮ B)) := by
    simp only [bihimp,himp_eq,_root_.imp,sup_comm]
  simp_rw [he]
  exact bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_right))
    (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const))

private theorem agreesOff_ext_rep {I : Type} (S N : Name I) : bSet.B_ext (fun B => agreesOff S B N) := by
  unfold agreesOff
  apply bSet.B_ext_iInf
  intro y
  apply bSet.B_ext_imp (h₁ := bSet.B_ext_const)
  apply bSet.B_ext_imp (h₁ := bSet.B_ext_const)
  have he (x : Name I) : bihimp (y ∈ᴮ S) (y ∈ᴮ x) =
      ((y ∈ᴮ x) ⟹ (y ∈ᴮ S)) ⊓ ((y ∈ᴮ S) ⟹ (y ∈ᴮ x)) := by
    simp only [bihimp,himp_eq,_root_.imp,sup_comm]
  simp_rw [he]
  exact bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const))
    (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_right))

private theorem agreesOff_ext_null {I : Type} (S B : Name I) : bSet.B_ext (agreesOff S B) :=
  bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ :=
    bSet.B_ext_imp (h₁ := bSet.B_ext_neg (h := bSet.B_ext_mem_right)) (h₂ := bSet.B_ext_const)))

private theorem namedSection_symmDiff_le {I : Type} (E F : SectionData I) (z : Name I) :
    (z ∈ᴮ namedBinarySection (E.val ∆ F.val) (E.property.symmDiff F.property)) ≤
      symmDiff (z ∈ᴮ namedBinarySection E.val E.property) (z ∈ᴮ namedBinarySection F.val F.property) := by
  let K : Bool → SectionData I := fun i =>
    if i then ⟨E.val ∩ F.valᶜ,E.property.inter F.property.compl⟩
    else ⟨F.val ∩ E.valᶜ,F.property.inter E.property.compl⟩
  have he : (⋃ i, (K i).val) = E.val ∆ F.val := by
    change (⨆ i : Bool, (K i).val) = E.val ∆ F.val
    rw [iSup_bool_eq]
    rfl
  have he' : namedBinarySection (⋃ i, (K i).val) (MeasurableSet.iUnion fun i => (K i).property) =
      namedBinarySection (E.val ∆ F.val) (E.property.symmDiff F.property) := by
    congr 1
  rw [← he',namedBinarySection_union_mem,iSup_bool_eq]
  change
    (z ∈ᴮ namedBinarySection (E.val ∩ F.valᶜ) (E.property.inter F.property.compl)) ⊔
      (z ∈ᴮ namedBinarySection (F.val ∩ E.valᶜ) (F.property.inter E.property.compl)) ≤ _
  rw [show (z ∈ᴮ namedBinarySection (E.val ∩ F.valᶜ) (E.property.inter F.property.compl)) =
      (z ∈ᴮ namedBinarySection E.val E.property) ⊓ (z ∈ᴮ namedBinarySection F.valᶜ F.property.compl)
      from namedBinarySection_inter_mem E ⟨F.valᶜ,F.property.compl⟩ z,
    show (z ∈ᴮ namedBinarySection (F.val ∩ E.valᶜ) (F.property.inter E.property.compl)) =
      (z ∈ᴮ namedBinarySection F.val F.property) ⊓ (z ∈ᴮ namedBinarySection E.valᶜ E.property.compl)
      from namedBinarySection_inter_mem F ⟨E.valᶜ,E.property.compl⟩ z,
    namedBinarySection_compl_mem E,namedBinarySection_compl_mem F,symmDiff,sdiff_eq,sdiff_eq]
  exact sup_le ((inf_le_inf_left _ inf_le_right).trans le_sup_left)
    ((inf_le_inf_left _ inf_le_right).trans le_sup_right)

private theorem measuredReps_codedNullDifference {I : Type} {Γ : Algebra I}
    (S N M : Name I) (E F : SectionData I)
    (hN : Γ ≤ randomCodedNull N) (hM : Γ ≤ randomCodedNull M)
    (hE : Γ ≤ agreesOff S (namedBinarySection E.val E.property) N)
    (hF : Γ ≤ agreesOff S (namedBinarySection F.val F.property) M) :
    Γ ≤ randomCodedNull (namedBinarySection (E.val ∆ F.val) (E.property.symmDiff F.property)) := by
  let D := namedBinarySection (E.val ∆ F.val) (E.property.symmDiff F.property)
  let sets (j : ℕ) := if j = 0 then N else M
  have hSet (j : ℕ) : Γ ≤ randomCodedNull (sets j) := by
    by_cases h : j = 0
    · simpa only [sets,h,if_true] using hN
    · simpa only [sets,h,if_false] using hM
  obtain ⟨c,hValid,hCover⟩ := countable_named_union_cover sets hSet
  refine le_iSup_of_le c (le_inf hValid (le_iInf fun z => ?_))
  rw [← deduction]
  let X := (z ∈ᴮ namedBinarySection E.val E.property)
  let Y := (z ∈ᴮ namedBinarySection F.val F.property)
  let U := (z ∈ᴮ N)
  let V := (z ∈ᴮ M)
  let Δ := Γ ⊓ (z ∈ᴮ D)
  have hBad : Δ ≤ U ⊔ V := by
    have hBot : Δ ⊓ (U ⊔ V)ᶜ ≤ ⊥ := by
      let Θ := Δ ⊓ (U ⊔ V)ᶜ
      have hΓ : Θ ≤ Γ := inf_le_left.trans inf_le_left
      have hD : Θ ≤ (z ∈ᴮ D) := inf_le_left.trans inf_le_right
      have hCar : Θ ≤ (z ∈ᴮ binaryCarrier I) :=
        bSet.mem_of_mem_subset (le_top.trans (namedBinarySection_subset ⟨E.val ∆ F.val,E.property.symmDiff F.property⟩)) hD
      have hOffN : Θ ≤ Uᶜ := inf_le_right.trans (compl_le_compl le_sup_left)
      have hOffM : Θ ≤ Vᶜ := inf_le_right.trans (compl_le_compl le_sup_right)
      have hx : Θ ≤ bihimp (z ∈ᴮ S) X :=
        (le_inf ((le_inf (hΓ.trans (hE.trans (iInf_le _ z))) hCar).trans bv_imp_elim) hOffN).trans bv_imp_elim
      have hy : Θ ≤ bihimp (z ∈ᴮ S) Y :=
        (le_inf ((le_inf (hΓ.trans (hF.trans (iInf_le _ z))) hCar).trans bv_imp_elim) hOffM).trans bv_imp_elim
      have hxy : Θ ≤ bihimp X Y :=
        (le_inf (hx.trans_eq (bihimp_comm _ _)) hy).trans (bihimp_triangle X (z ∈ᴮ S) Y)
      have hd : Θ ≤ symmDiff X Y := hD.trans (namedSection_symmDiff_le E F z)
      exact (le_inf hxy hd).trans_eq (by rw [← compl_bihimp,inf_compl_eq_bot])
    have hImp := deduction.mp hBot
    simpa only [_root_.imp,compl_compl,sup_bot_eq] using hImp
  have hcN : Γ ⊓ U ≤ randomNullCodeCovers c z := by
    simpa only [sets,if_pos rfl,U] using hCover 0 z
  have hcM : Γ ⊓ V ≤ randomNullCodeCovers c z := by
    simpa only [sets,show (1 : ℕ) ≠ 0 by decide,if_false,V] using hCover 1 z
  refine (le_inf inf_le_left hBad).trans ?_
  rw [inf_sup_left]
  exact sup_le hcN hcM

private def completedProbabilityValue {I : Type} (S p : Name I) : Algebra I :=
  ⨆ B : Name I, ((B ∈ᴮ binaryBorel I) ⊓ (bSet.pair B p ∈ᴮ measuredSectionProbabilityGraph I)) ⊓
    ⨆ N : Name I, (N ∈ᴮ binaryCodedNullFamily I) ⊓ agreesOff S B N

private theorem completedProbability_ext_left {I : Type} (p : Name I) :
    bSet.B_ext (fun S => completedProbabilityValue S p) :=
  bSet.B_ext_iSup (h := fun B => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iSup (h := fun N =>
    bSet.B_ext_inf bSet.B_ext_const (agreesOff_ext_left B N))))

private theorem completedProbability_ext_right {I : Type} (S : Name I) :
    bSet.B_ext (completedProbabilityValue S) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf
    (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right) bSet.B_ext_const)

private theorem completedProbability_rep_data {I : Type} {Γ : Algebra I} {S p : Name I}
    (h : Γ ≤ completedProbabilityValue S p) :
    ∃ E : SectionData I, ∃ N : Name I, (Γ ≤ randomCodedNull N) ∧
      (Γ ≤ agreesOff S (namedBinarySection E.val E.property) N) ∧
      (Γ ≤ p =ᴮ namedBinarySectionProbability E.val E.property) := by
  let T (B : Name I) := ((B ∈ᴮ binaryBorel I) ⊓ (bSet.pair B p ∈ᴮ measuredSectionProbabilityGraph I)) ⊓
    ⨆ N : Name I, (N ∈ᴮ binaryCodedNullFamily I) ⊓ agreesOff S B N
  have hT : bSet.B_ext T := bSet.B_ext_inf
    (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_left)
    (bSet.B_ext_iSup (h := fun N => bSet.B_ext_inf bSet.B_ext_const (agreesOff_ext_rep S N)))
  obtain ⟨B,hB⟩ := bSet.exists_convert (ϕ := T) h hT
  obtain ⟨N,hN⟩ := bSet.exists_convert (hB.trans inf_le_right)
    (bSet.B_ext_inf bSet.B_ext_mem_left (agreesOff_ext_null S B))
  have hBorel : Γ ≤ B ∈ᴮ binaryBorel I := hB.trans (inf_le_left.trans inf_le_left)
  have hMeas := bSet.mem_of_mem_subset (le_top.trans (binaryBorel_subset_sections I)) hBorel
  obtain ⟨E,hEq⟩ := measuredSectionFamily_represents hMeas
  have hNull : Γ ≤ randomCodedNull N := (hN.trans inf_le_left).trans ((binaryCodedNullFamily_mem N).le.trans inf_le_right)
  have hOff : Γ ≤ agreesOff S (namedBinarySection E.val E.property) N :=
    bSet.bv_rw'' hEq (hN.trans inf_le_right) (agreesOff_ext_rep S N)
  have hP : Γ ≤ p =ᴮ namedBinarySectionProbability E.val E.property :=
    bSet.eq_of_is_func_of_eq (le_top.trans (measuredSectionProbabilityGraph_is_func I)) hEq
      (hB.trans (inf_le_left.trans inf_le_right)) (le_top.trans (measuredSectionProbabilityGraph_mem E))
  exact ⟨E,N,hNull,hOff,hP⟩

private theorem completedProbability_functional {I : Type} {Γ : Algebra I} {S p q : Name I}
    (hp : Γ ≤ completedProbabilityValue S p) (hq : Γ ≤ completedProbabilityValue S q) : Γ ≤ p =ᴮ q := by
  obtain ⟨E,N,hN,hOffE,hE⟩ := completedProbability_rep_data hp
  obtain ⟨F,M,hM,hOffF,hF⟩ := completedProbability_rep_data hq
  have hNull := measuredReps_codedNullDifference S N M E F hN hM hOffE hOffF
  exact bSet.bv_trans hE (bSet.bv_trans (namedBinarySectionProbability_congr_codedNull E F hNull) (bSet.bv_symm hF))

private def completedPairValue {I : Type} (x : Name I) : Algebra I :=
  ⨆ S : Name I, ⨆ p : Name I, (x =ᴮ bSet.pair S p) ⊓ completedProbabilityValue S p

private theorem completedPairValue_ext {I : Type} : bSet.B_ext (@completedPairValue I) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const))

private theorem completedPairValue_pair {I : Type} (S p : Name I) :
    completedPairValue (bSet.pair S p) = completedProbabilityValue S p := by
  apply le_antisymm
  · apply iSup_le
    intro T
    apply iSup_le
    intro q
    have h := bSet.pair_eq_pair_iff.mp (inf_le_left :
      (bSet.pair S p =ᴮ bSet.pair T q) ⊓ completedProbabilityValue T q ≤ (bSet.pair S p =ᴮ bSet.pair T q))
    have h₁ := bSet.bv_rw'' (bSet.bv_symm h.1) inf_le_right (completedProbability_ext_left q)
    exact bSet.bv_rw'' (bSet.bv_symm h.2) h₁ (completedProbability_ext_right S)
  · exact le_iSup_of_le S (le_iSup_of_le p (le_inf bSet.bv_refl le_rfl))

/-- The complete probability graph is a typed set of ordered pairs, using
the same probabilities as the original Borel representatives. -/
def completedBinaryProbabilityGraph (I : Type) : Name I :=
  let U := bSet.prod (binaryCompletedFamily I) (dedekindCutSpace I)
  bSet.subset.mk (u := U) (fun i => completedPairValue (U.func i))

private theorem completedBinaryProbabilityGraph_pair {I : Type} (S p : Name I) :
    (bSet.pair S p ∈ᴮ completedBinaryProbabilityGraph I) =
      (bSet.pair S p ∈ᴮ bSet.prod (binaryCompletedFamily I) (dedekindCutSpace I)) ⊓ completedProbabilityValue S p := by
  unfold completedBinaryProbabilityGraph
  rw [A4Borel.comprehension_mem_value _ _ completedPairValue_ext,completedPairValue_pair]

/-- The actual completed probability graph supplies a measurable section
representative and an internally coded exceptional set on the given condition. -/
theorem completedBinaryProbabilityGraph_represents {I : Type} {Γ : Algebra I} {S p : Name I}
    (h : Γ ≤ bSet.pair S p ∈ᴮ completedBinaryProbabilityGraph I) :
    ∃ E : SectionData I, ∃ N : Name I, (Γ ≤ randomCodedNull N) ∧
      (Γ ≤ ⨅ y : Name I, (y ∈ᴮ binaryCarrier I) ⟹
        ((y ∈ᴮ N)ᶜ ⟹ bihimp (y ∈ᴮ S) (y ∈ᴮ namedBinarySection E.val E.property))) ∧
      (Γ ≤ p =ᴮ namedBinarySectionProbability E.val E.property) :=
  completedProbability_rep_data (h.trans ((completedBinaryProbabilityGraph_pair S p).le.trans inf_le_right))

private theorem namedSectionProbability_mem_cutSpace {I : Type} (E : SectionData I) :
    (⊤ : Algebra I) ≤ namedBinarySectionProbability E.val E.property ∈ᴮ dedekindCutSpace I := by
  rw [dedekindCutSpace_mem_value]
  exact le_inf (bSet.bv_powerset_spec.mp (measurableRationalCutName_subset _ _))
    (namedBinarySectionProbability_isDedekind E.val E.property).ge

private theorem completedBinaryProbabilityGraph_unique {I : Type} {Γ : Algebra I} {S T p q : Name I}
    (h₁ : Γ ≤ bSet.pair S p ∈ᴮ completedBinaryProbabilityGraph I)
    (h₂ : Γ ≤ bSet.pair T q ∈ᴮ completedBinaryProbabilityGraph I) (hST : Γ ≤ S =ᴮ T) :
    Γ ≤ p =ᴮ q := by
  have hp : Γ ≤ completedProbabilityValue S p :=
    h₁.trans ((completedBinaryProbabilityGraph_pair S p).le.trans inf_le_right)
  have hq : Γ ≤ completedProbabilityValue T q :=
    h₂.trans ((completedBinaryProbabilityGraph_pair T q).le.trans inf_le_right)
  exact completedProbability_functional hp
    (bSet.bv_rw'' (bSet.bv_symm hST) hq (completedProbability_ext_left q))

set_option maxHeartbeats 900000 in
/-- Internal totality and uniqueness of completed fair probability,
including the proof that every graph entry belongs to its typed product. -/
theorem completedBinaryProbabilityGraph_is_function (I : Type) :
    (⊤ : Algebra I) ≤ bSet.is_function (binaryCompletedFamily I) (dedekindCutSpace I)
      (completedBinaryProbabilityGraph I) := by
  refine le_inf (le_inf ?_ ?_) bSet.subset.mk_subset
  · refine le_iInf fun S => le_iInf fun T => le_iInf fun p => le_iInf fun q => ?_
    rw [← deduction,top_inf_eq,← deduction]
    exact completedBinaryProbabilityGraph_unique (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) inf_le_right
  · apply le_iInf
    intro S
    rw [← deduction,top_inf_eq]
    let Γ := (S ∈ᴮ binaryCompletedFamily I)
    have h : Γ ≤ ⨆ B : Name I, (B ∈ᴮ binaryBorel I) ⊓
        ⨆ N : Name I, (N ∈ᴮ binaryCodedNullFamily I) ⊓ agreesOff S B N := by
      change Γ ≤ completedSetValue (binaryCarrier I) (binaryBorel I) (binaryCodedNullFamily I) S
      exact (completedTestFamily_mem _ _ _ S).le.trans inf_le_right
    obtain ⟨B,hB⟩ := bSet.exists_convert h (bSet.B_ext_inf bSet.B_ext_mem_left
      (bSet.B_ext_iSup (h := fun N => bSet.B_ext_inf bSet.B_ext_const (agreesOff_ext_rep S N))))
    have hMeas := bSet.mem_of_mem_subset (le_top.trans (binaryBorel_subset_sections I)) (hB.trans inf_le_left)
    obtain ⟨E,hE⟩ := measuredSectionFamily_represents hMeas
    let p := namedBinarySectionProbability E.val E.property
    have hp : (⊤ : Algebra I) ≤ p ∈ᴮ dedekindCutSpace I := namedSectionProbability_mem_cutSpace E
    have hPair : Γ ≤ bSet.pair B p ∈ᴮ measuredSectionProbabilityGraph I :=
      bSet.mem_congr (bSet.pair_congr (bSet.bv_symm hE) bSet.bv_refl) bSet.bv_refl
        (le_top.trans (measuredSectionProbabilityGraph_mem E))
    refine le_iSup_of_le p (le_inf (le_top.trans hp) ?_)
    rw [completedBinaryProbabilityGraph_pair]
    exact le_inf (bSet.prod_mem le_rfl (le_top.trans hp)) (le_iSup_of_le B
      (le_inf (le_inf (hB.trans inf_le_left) hPair) (hB.trans inf_le_right)))

private theorem empty_mem_binaryCodedNullFamily (I : Type) :
    (⊤ : Algebra I) ≤ (∅ : Name I) ∈ᴮ binaryCodedNullFamily I := by
  rw [binaryCodedNullFamily_mem]
  obtain ⟨c,hValid,_⟩ := exists_joinedCode (fun _ => (∅ : Name I))
  refine le_inf bSet.empty_subset (le_iSup_of_le c (le_inf hValid (le_iInf fun y => ?_)))
  rw [← deduction,top_inf_eq]
  exact (bSet.bot_of_mem_empty le_rfl).trans bot_le

private theorem agreesOff_self {I : Type} (S N : Name I) : (⊤ : Algebra I) ≤ agreesOff S S N := by
  apply le_iInf
  intro y
  rw [bihimp_self,← deduction,← deduction]
  exact le_top

/-- Every Borel event belongs to the completion by using the empty
exceptional set. -/
theorem binaryBorel_subset_completed (I : Type) :
    (⊤ : Algebra I) ≤ binaryBorel I ⊆ᴮ binaryCompletedFamily I := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro S
  rw [← deduction,top_inf_eq]
  change (S ∈ᴮ binaryBorel I) ≤ S ∈ᴮ completedTestFamily (binaryCarrier I) (binaryBorel I) (binaryCodedNullFamily I)
  rw [completedTestFamily_mem]
  have hSigma : (⊤ : Algebra I) ≤ A4Borel.sigmaFamilyValue (binaryCarrier I) (binaryBorel I) :=
    A4Borel.generatedBorelName_sigmaFamily _ _
  have hSub : (⊤ : Algebra I) ≤ binaryBorel I ⊆ᴮ bSet.bv_powerset (binaryCarrier I) :=
    hSigma.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
  refine le_inf (bSet.bv_powerset_spec.mpr (bSet.mem_of_mem_subset (le_top.trans hSub) le_rfl)) ?_
  exact le_iSup_of_le S (le_inf le_rfl (le_iSup_of_le (∅ : Name I)
    (le_inf (le_top.trans (empty_mem_binaryCodedNullFamily I)) (le_top.trans (agreesOff_self S _)))))

/-- On Borel events the completed graph gives the original graph's
probability, under every Boolean condition. -/
theorem completedBinaryProbabilityGraph_extendsBorel {I : Type} {Γ : Algebra I} {S p : Name I}
    (hS : Γ ≤ S ∈ᴮ binaryBorel I) (hp : Γ ≤ bSet.pair S p ∈ᴮ measuredSectionProbabilityGraph I) :
    Γ ≤ bSet.pair S p ∈ᴮ completedBinaryProbabilityGraph I := by
  have hP : Γ ≤ completedProbabilityValue S p := le_iSup_of_le S (le_inf (le_inf hS hp)
    (le_iSup_of_le (∅ : Name I) (le_inf (le_top.trans (empty_mem_binaryCodedNullFamily I))
      (le_top.trans (agreesOff_self S _)))))
  obtain ⟨E,_,_,_,hEq⟩ := completedProbability_rep_data hP
  have hPoint : Γ ≤ p ∈ᴮ dedekindCutSpace I :=
    bSet.bv_rw' (H := hEq) (ϕ := fun q => q ∈ᴮ dedekindCutSpace I) (h_congr := bSet.B_ext_mem_left)
      (H_new := le_top.trans (namedSectionProbability_mem_cutSpace E))
  rw [completedBinaryProbabilityGraph_pair]
  exact le_inf (bSet.prod_mem (bSet.mem_of_mem_subset (le_top.trans (binaryBorel_subset_completed I)) hS)
    hPoint) hP

/-- A Borel section representative supplies the completed probability
of an event that agrees with it outside a coded-null set. -/
theorem completedBinaryProbabilityGraph_of_representation {I : Type} {Γ : Algebra I} (S N : Name I)
    (E : SectionData I) (hSub : Γ ≤ S ⊆ᴮ binaryCarrier I)
    (hB : Γ ≤ namedBinarySection E.val E.property ∈ᴮ binaryBorel I) (hN : Γ ≤ N ∈ᴮ binaryCodedNullFamily I)
    (hOff : Γ ≤ ⨅ y : Name I, (y ∈ᴮ binaryCarrier I) ⟹ ((y ∈ᴮ N)ᶜ ⟹
      bihimp (y ∈ᴮ S) (y ∈ᴮ namedBinarySection E.val E.property))) :
    Γ ≤ bSet.pair S (namedBinarySectionProbability E.val E.property) ∈ᴮ completedBinaryProbabilityGraph I := by
  have hComplete : Γ ≤ S ∈ᴮ binaryCompletedFamily I := by
    unfold binaryCompletedFamily
    rw [completedTestFamily_mem]
    exact le_inf hSub (le_iSup_of_le _ (le_inf hB (le_iSup_of_le N (le_inf hN hOff))))
  rw [completedBinaryProbabilityGraph_pair]
  exact le_inf (bSet.prod_mem hComplete (le_top.trans (namedSectionProbability_mem_cutSpace E)))
    (le_iSup_of_le _ (le_inf (le_inf hB (le_top.trans (measuredSectionProbabilityGraph_mem E)))
      (le_iSup_of_le N (le_inf hN hOff))))

#print axioms completedBinaryProbabilityGraph_is_function
#print axioms completedBinaryProbabilityGraph_extendsBorel

end A4Probability
