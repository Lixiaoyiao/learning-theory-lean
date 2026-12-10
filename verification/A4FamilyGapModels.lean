import A4NullIdealModel
import A4FirstOrderFamilyGap

/-! The covering-family argument under CH and in the random model. -/

open Lattice LeanPapers.DirectSums.Risk
open scoped Flypitch bSet Cardinal

noncomputable section

namespace A4FamilyGap

section BooleanModels

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def valueGraph (u : bSet B) (F : bSet B → bSet B)
    (hF : ∀ a b, a =ᴮ b ≤ F a =ᴮ F b) : bSet B :=
  bSet.functionMk (fun i => F (u.func i)) (fun i j => hF (u.func i) (u.func j))

private theorem valueGraph_pair (u : bSet B) (F : bSet B → bSet B)
    (hF : ∀ a b, a =ᴮ b ≤ F a =ᴮ F b) (a : bSet B) :
    (a ∈ᴮ u) ≤ bSet.pair a (F a) ∈ᴮ valueGraph u F hF := by
  nth_rw 1 [bSet.mem_unfold]
  apply iSup_le
  intro i
  have he : u.bval i ⊓ (a =ᴮ u.func i) ≤ u.func i =ᴮ a := bSet.bv_symm inf_le_right
  have hMem : u.bval i ≤ bSet.pair (u.func i) (F (u.func i)) ∈ᴮ valueGraph u F hF := by
    exact bSet.functionMk_self (u := u) (F := fun j => F (u.func j))
      (h_congr := fun j k => hF (u.func j) (u.func k)) (i := i)
  exact bSet.mem_congr (bSet.pair_congr he (he.trans (hF (u.func i) a))) bSet.bv_refl
    (inf_le_left.trans hMem)

private theorem valueGraph_function {Γ : B} {u v : bSet B} (F : bSet B → bSet B)
    (hF : ∀ a b, a =ᴮ b ≤ F a =ᴮ F b)
    (hValue : ∀ a, Γ ⊓ (a ∈ᴮ u) ≤ F a ∈ᴮ v) : Γ ≤ bSet.is_func' u v (valueGraph u F hF) := by
  apply le_inf (le_top.trans (bSet.functionMk_is_func _ _))
  apply le_iInf
  intro a
  rw [← deduction]
  exact le_iSup_of_le (F a) (le_inf (hValue a) (inf_le_right.trans (valueGraph_pair u F hF a)))

private theorem singleton_countable (a : bSet B) : (⊤ : B) ≤ bSet.injects_into ({a} : bSet B) bSet.omega := by
  let u : bSet B := {a}
  let F : bSet B → bSet B := fun _ => bSet.of_nat 0
  have hF (x y : bSet B) : (x =ᴮ y) ≤ F x =ᴮ F y := le_top.trans bSet.bv_refl
  have hFun : (⊤ : B) ≤ bSet.is_func' u bSet.omega (valueGraph u F hF) :=
    valueGraph_function F hF (fun _ => bSet.of_nat_mem_omega)
  have hInj : (⊤ : B) ≤ bSet.is_inj (valueGraph u F hF) := by
    apply bSet.functionMk_inj_of_inj
    intro i j hn
    change Option PEmpty at i j
    cases i with
    | none => cases j with
      | none => exact (hn rfl).elim
      | some p => cases p
    | some p => cases p
  exact le_iSup_of_le (valueGraph u F hF) (le_inf hFun hInj)

private theorem singleton_subset {Γ : B} {a u : bSet B} (h : Γ ≤ a ∈ᴮ u) : Γ ≤ ({a} : bSet B) ⊆ᴮ u := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro z
  rw [← deduction]
  exact bSet.mem_congr (bSet.eq_of_mem_singleton inf_le_right) bSet.bv_refl (inf_le_left.trans h)

local notation "R" => (bSet.bv_powerset (bSet.omega : bSet B))

private theorem CH_surjects_onto_reals {Γ : B} {x : bSet B}
    (hCH : Γ ≤ bSet.CH₂) (hOrdinal : Γ ≤ bSet.Ord x) (hUncountable : Γ ≤ (bSet.larger_than bSet.omega x)ᶜ) :
    Γ ≤ bSet.surjects_onto x R := by
  apply bSet.surjects_onto_of_larger_than_and_exists_mem
  · have h := hCH.trans (compl_le_compl (le_iSup
      (fun y : bSet B => bSet.Ord y ⊓ (bSet.larger_than bSet.omega y)ᶜ ⊓ (bSet.larger_than y R)ᶜ) x))
    rw [← compl_compl (bSet.larger_than x R)]
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    apply bv_absurd (bSet.Ord x ⊓ (bSet.larger_than bSet.omega x)ᶜ ⊓ (bSet.larger_than x R)ᶜ)
    · exact le_inf (le_inf (inf_le_left.trans hOrdinal) (inf_le_left.trans hUncountable)) inf_le_right
    · exact inf_le_left.trans h
  · exact le_iSup_of_le (∅ : bSet B) (bSet.bv_powerset_spec.mp bSet.empty_subset)

/-- Under CH, a family containing all countable sets covers the reals using
singletons indexed by any uncountable ordinal. -/
theorem exists_named_cover_under_CH {Γ : B} {x N : bSet B}
    (hCH : Γ ≤ bSet.CH₂) (hOrdinal : Γ ≤ bSet.Ord x) (hUncountable : Γ ≤ (bSet.larger_than bSet.omega x)ᶜ)
    (hCount : Γ ≤ ⨅ T : bSet B, ((T ⊆ᴮ R) ⊓ bSet.injects_into T bSet.omega) ⟹ (T ∈ᴮ N)) :
    Γ ≤ ⨆ f : bSet B, bSet.is_func f ⊓
      (⨅ i : bSet B, (i ∈ᴮ x) ⟹ ⨆ c : bSet B, (bSet.pair i c ∈ᴮ f) ⊓ (c ∈ᴮ N)) ⊓
      (⨅ z : bSet B, (z ∈ᴮ R) ⟹
        ⨆ i : bSet B, (i ∈ᴮ x) ⊓ ⨆ c : bSet B, (bSet.pair i c ∈ᴮ f) ⊓ (z ∈ᴮ c)) := by
  have hS := CH_surjects_onto_reals hCH hOrdinal hUncountable
  let F (a : bSet B) : bSet B := {a}
  have hF (a b : bSet B) : (a =ᴮ b) ≤ F a =ᴮ F b := bSet.eq_singleton_of_eq le_rfl
  let g := valueGraph R F hF
  have hOne (a : bSet B) : Γ ⊓ (a ∈ᴮ R) ≤ F a ∈ᴮ N := by
    have hi : Γ ⊓ (a ∈ᴮ R) ≤ ((F a ⊆ᴮ R) ⊓ bSet.injects_into (F a) bSet.omega) ⟹ (F a ∈ᴮ N) :=
      inf_le_left.trans (hCount.trans (iInf_le _ (F a)))
    exact (le_inf hi (le_inf (singleton_subset inf_le_right) (le_top.trans (singleton_countable a)))).trans bv_imp_elim
  refine (le_inf hS le_rfl).trans ?_
  rw [bSet.surjects_onto,iSup_inf_eq']
  apply iSup_le
  intro f
  let Δ := bSet.is_surj_onto x R f ⊓ Γ
  have hf : Δ ≤ bSet.is_func' x R f := inf_le_left.trans inf_le_left
  have hg : Δ ≤ bSet.is_func' R N g :=
    inf_le_right.trans (valueGraph_function F hF hOne)
  let cGraph := bSet.is_func'_comp hf hg
  refine le_iSup_of_le cGraph (le_inf (le_inf (bSet.is_func'_comp_is_func hf hg) ?_) ?_)
  · have hTotal := bSet.is_func'_comp_is_total hf hg
    refine hTotal.trans (iInf_mono fun i => ?_)
    have he : (⨆ c : bSet B, (c ∈ᴮ N) ⊓ (bSet.pair i c ∈ᴮ cGraph)) =
        (⨆ c : bSet B, (bSet.pair i c ∈ᴮ cGraph) ⊓ (c ∈ᴮ N)) := iSup_congr fun _ => inf_comm _ _
    rw [he]
  · apply le_iInf
    intro z
    rw [← deduction]
    let Ξ := Δ ⊓ (z ∈ᴮ R)
    have hSurj : Ξ ≤ bSet.is_surj x R f := inf_le_left.trans (inf_le_left.trans inf_le_right)
    have hCover : Ξ ≤ ⨆ i : bSet B, (i ∈ᴮ x) ⊓ (bSet.pair i z ∈ᴮ f) :=
      (le_inf (hSurj.trans (iInf_le _ z)) inf_le_right).trans bv_imp_elim
    refine (le_inf le_rfl hCover).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    let Ω := Ξ ⊓ ((i ∈ᴮ x) ⊓ (bSet.pair i z ∈ᴮ f))
    have hi : Ω ≤ i ∈ᴮ x := inf_le_right.trans inf_le_left
    have hz : Ω ≤ z ∈ᴮ R := inf_le_left.trans inf_le_right
    have hN : Ω ≤ F z ∈ᴮ N :=
      (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right)) hz).trans (hOne z)
    have hPair : Ω ≤ bSet.pair i (F z) ∈ᴮ cGraph :=
      (bSet.mem_is_func'_comp_iff hf hg).mpr ⟨hi,hN,le_iSup_of_le z
        (le_inf hz (le_inf (inf_le_right.trans inf_le_right) (hz.trans (valueGraph_pair R F hF z))))⟩
    exact le_iSup_of_le i (le_inf hi (le_iSup_of_le (F z) (le_inf hPair (le_top.trans bSet.mem_singleton))))

theorem CH_refutes_familyGapValue (x N : bSet B) :
    bSet.CH₂ ⊓ ((bSet.Ord x ⊓ (bSet.larger_than bSet.omega x)ᶜ) ⊓ familyGapValue x N) ≤ ⊥ := by
  let Γ := bSet.CH₂ ⊓ ((bSet.Ord x ⊓ (bSet.larger_than bSet.omega x)ᶜ) ⊓ familyGapValue x N)
  have hOrd : Γ ≤ bSet.Ord x := inf_le_right.trans (inf_le_left.trans inf_le_left)
  have hUncountable : Γ ≤ (bSet.larger_than bSet.omega x)ᶜ := inf_le_right.trans (inf_le_left.trans inf_le_right)
  have hGap : Γ ≤ familyGapValue x N := inf_le_right.trans inf_le_right
  have hCount := (show Γ ≤ (⨅ T : bSet B, ((T ⊆ᴮ R) ⊓ bSet.injects_into T bSet.omega) ⟹ (T ∈ᴮ N)) from
    hGap.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  have hNo : Γ ≤ ⨅ f : bSet B, (namedFamilyCoverValue x N f)ᶜ := hGap.trans inf_le_right
  rw [← compl_iSup] at hNo
  exact bv_absurd _ (exists_named_cover_under_CH inf_le_left hOrd hUncountable hCount) hNo

end BooleanModels

section RandomModel

private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev RandomAlgebra := RandomRealProbabilityAlgebra Coordinates
private abbrev Name := bSet RandomAlgebra
private abbrev ordinal := PSet.card_ex (Cardinal.aleph 1)
private abbrev realNames : Name := bSet.bv_powerset bSet.omega
private abbrev subsetsOfReals : Name := bSet.bv_powerset realNames

/-- The named family of binary-real subsets admitting a valid covering code. -/
def codedNullFamily : Name :=
  bSet.subset.mk (u := subsetsOfReals) (fun i => randomCodedNull (subsetsOfReals.func i))

theorem codedNullFamily_mem (T : Name) : (T ∈ᴮ codedNullFamily) = (T ∈ᴮ subsetsOfReals) ⊓ randomCodedNull T := by
  apply le_antisymm
  · apply le_inf (bSet.mem_of_mem_subset.mk le_rfl)
    refine ((bSet.mem_subset.mk_iff (x := subsetsOfReals)).mp le_rfl).trans ?_
    apply iSup_le
    intro i
    apply le_trans _ (randomCodedNull_ext (subsetsOfReals.func i) T)
    apply le_inf
    · rw [bSet.bv_eq_symm]
      exact inf_le_left
    · exact inf_le_right.trans inf_le_left
  · apply (bSet.mem_subset.mk_iff (x := subsetsOfReals)).mpr
    rw [bSet.mem_unfold, iSup_inf_eq']
    apply iSup_le
    intro i
    apply le_iSup_of_le i
    refine le_inf (inf_le_left.trans inf_le_right) (le_inf ?_ (inf_le_left.trans inf_le_left))
    exact (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans (randomCodedNull_ext T (subsetsOfReals.func i))

private theorem codedNullFamily_contains_countable : (⊤ : RandomAlgebra) ≤
    ⨅ T : Name, ((T ⊆ᴮ realNames) ⊓ bSet.injects_into T bSet.omega) ⟹ (T ∈ᴮ codedNullFamily) := by
  apply le_iInf
  intro T
  rw [← deduction,codedNullFamily_mem]
  exact le_inf (bSet.bv_powerset_spec.mp (inf_le_right.trans inf_le_left))
    (randomModel_countable_coded_null T (inf_le_right.trans inf_le_right))

private theorem codedNullFamily_no_cover (f : Name) :
    namedFamilyCoverValue (bSet.check ordinal) codedNullFamily f = ⊥ := by
  apply le_antisymm _ bot_le
  refine le_trans ?_ (randomModel_no_omegaOne_named_null_set_cover f).le
  change namedCodeCover ordinal f (fun T => T ∈ᴮ codedNullFamily) (fun T z => z ∈ᴮ T) ≤ _
  unfold namedCodeCover
  refine inf_le_inf_right _ (inf_le_inf_left _ ?_)
  apply iInf_mono
  intro i
  rw [← deduction]
  refine bv_imp_elim.trans (iSup_mono fun c => inf_le_inf_left _ ?_)
  exact (codedNullFamily_mem c).le.trans inf_le_right

theorem randomModel_familyGap : (⊤ : RandomAlgebra) ≤
    (bSet.Ord (bSet.check ordinal) ⊓ (bSet.larger_than bSet.omega (bSet.check ordinal))ᶜ) ⊓
      familyGapValue (bSet.check ordinal) codedNullFamily := by
  apply le_inf (le_inf (bSet.Ord_card_ex _) (randomModel_omega_lt_aleph_one Coordinates))
  refine le_inf (le_inf (le_inf bSet.subset.mk_subset codedNullFamily_contains_countable) ?_) ?_
  · refine le_iSup_of_le randomSmallFamily (le_inf (le_inf randomSmallFamily_subset randomSmallFamily_injects_omegaOne) ?_)
    rw [codedNullFamily_mem,randomSmallFamily_named_not_null,inf_bot_eq,compl_bot]
  · apply le_iInf
    intro f
    rw [codedNullFamily_no_cover,compl_bot]

end RandomModel

section Independence

open Fol collapse_algebra

/-- The random-real algebra forces the closed family-gap sentence. -/
theorem randomModel_forces_familyGapSentence : (⊤ : RandomAlgebra) ⊩[V RandomAlgebra] familyGapSentence := by
  change (⊤ : RandomAlgebra) ≤ ⟦familyGapSentence⟧[V RandomAlgebra]
  rw [familyGapSentence_realize]
  exact le_iSup_of_le (bSet.check ordinal) (le_iSup_of_le codedNullFamily randomModel_familyGap)

/-- Any Boolean model satisfying CH refutes the same closed sentence. -/
theorem forces_neg_familyGapSentence_of_CH {B : Type} [NontrivialCompleteBooleanAlgebra B]
    (hCH : (⊤ : B) ⊩[V B] CH_f) : (⊤ : B) ⊩[V B] (bd_not familyGapSentence : sentence L_ZFC) := by
  change (⊤ : B) ≤ ⟦(bd_not familyGapSentence : sentence L_ZFC)⟧[V B]
  rw [boolean_realize_sentence_not,familyGapSentence_realize,compl_iSup]
  apply le_iInf
  intro x
  rw [compl_iSup]
  apply le_iInf
  intro N
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  exact (inf_le_inf_right _ (CH_f_sound.mp hCH)).trans (CH_refutes_familyGapValue x N)

/-- The closed first-order covering-family gap is independent of ZFC. -/
theorem independence_of_familyGapSentence : independent ZFC familyGapSentence := by
  constructor
  · exact unprovable_of_model_neg (V 𝔹_collapse) bSet_models_ZFC nontrivial_bot_lt_top
      (forces_neg_familyGapSentence_of_CH V_𝔹_collapse_models_CH)
  · apply unprovable_of_model_neg (V RandomAlgebra) bSet_models_ZFC nontrivial_bot_lt_top
    exact forced_in_not.mpr randomModel_forces_familyGapSentence

end Independence

#print axioms exists_named_cover_under_CH
#print axioms codedNullFamily_mem
#print axioms randomModel_forces_familyGapSentence
#print axioms forces_neg_familyGapSentence_of_CH
#print axioms independence_of_familyGapSentence

end A4FamilyGap
