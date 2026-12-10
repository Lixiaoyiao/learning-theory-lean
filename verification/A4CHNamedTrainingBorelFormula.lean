import A4CHNamedTrainingCylinderFormula

/-! The cylinder-generated sigma algebra of a finite function record
is exactly the named training Borel algebra used by the IID law. -/

open Fol Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev Tm (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : Tm n := bd_var i

def namedTrainingBorelGenerators (n : ℕ) (X σ : bSet B) : bSet B :=
  let S := bSet.bv_powerset (namedIidTrainingTuple X n)
  bSet.subset.mk (u := S) (fun i => namedTrainingBorelGeneratorValue n X σ (S.func i))

theorem namedTrainingBorelGenerators_mem (n : ℕ) (X σ C : bSet B) :
    (C ∈ᴮ namedTrainingBorelGenerators n X σ) = namedTrainingBorelGeneratorValue n X σ C := by
  unfold namedTrainingBorelGenerators
  have hExt : bSet.B_ext (namedTrainingBorelGeneratorValue n X σ) :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left)
  rw [comprehension_mem_value _ _ hExt]
  apply le_antisymm inf_le_right
  refine le_inf ?_ le_rfl
  unfold namedTrainingBorelGeneratorValue
  apply iSup_le
  intro E
  exact bSet.mem_congr (bSet.bv_symm inf_le_right) bSet.bv_refl
    (bSet.bv_powerset_spec.mp bSet.subset.mk_subset)

private theorem nestedTrainingGenerators_mem (n : ℕ) (X σ C : bSet B) :
    (C ∈ᴮ namedIidCylinderGenerators n (namedIidCarrier n X) σ) =
      (C ∈ᴮ bSet.bv_powerset (namedIidCarrier n X)) ⊓ iidCylinderGeneratorValue n (namedIidCarrier n X) σ C := by
  unfold namedIidCylinderGenerators
  exact comprehension_mem_value _ _ (bSet.B_ext_iSup
    (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left)) C

private theorem recordRestore_tuple_congr {D : B} (n : ℕ) (a b : Fin n → bSet B)
    (h : ∀ i, D ≤ a i =ᴮ b i) : D ≤ atomicTupleName n a =ᴮ atomicTupleName n b := by
  induction n with
  | zero => exact bSet.bv_refl
  | succ n ih => exact bSet.pair_congr (h 0) (ih _ _ (fun i => h i.succ))

private def trainingArrayRestore (n : ℕ) (X W : bSet B) : bSet B :=
  let S := namedIidTrainingTuple X n
  bSet.subset.mk (u := S) (fun i => ⨆ q : Fin n → bSet B,
    (S.func i =ᴮ namedTrainingArrayGraph q) ⊓ (atomicTupleName n q ∈ᴮ W))

private theorem trainingArrayRestore_lookup (n : ℕ) (X s : bSet B) :
    ∃ u : Fin n → bSet B, ((s ∈ᴮ namedIidTrainingTuple X n) ≤ atomicTupleName n u ∈ᴮ namedIidCarrier n X) ∧
      ((s ∈ᴮ namedIidTrainingTuple X n) ≤ s =ᴮ namedTrainingArrayGraph u) ∧
      ∀ W : bSet B, (s ∈ᴮ trainingArrayRestore n X W) =
        (s ∈ᴮ namedIidTrainingTuple X n) ⊓ (atomicTupleName n u ∈ᴮ W) := by
  let D := s ∈ᴮ namedIidTrainingTuple X n
  obtain ⟨u,hu,he⟩ := namedTrainingArrayGraph_exists (show D ≤ _ from le_rfl)
  refine ⟨u,(le_iInf hu).trans_eq (namedIidCylinder_mem_tuple n (fun _ => X) u).symm,he,fun W => ?_⟩
  unfold trainingArrayRestore
  rw [comprehension_mem_value _ _ (bSet.B_ext_iSup
    (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)),inf_iSup_eq']
  apply le_antisymm
  · apply iSup_le
    intro q
    have heq : D ⊓ ((s =ᴮ namedTrainingArrayGraph q) ⊓ (atomicTupleName n q ∈ᴮ W)) ≤
        namedTrainingArrayGraph u =ᴮ namedTrainingArrayGraph q :=
      bSet.bv_trans (bSet.bv_symm (inf_le_left.trans he))
      (inf_le_right.trans inf_le_left)
    have hq : D ⊓ ((s =ᴮ namedTrainingArrayGraph q) ⊓ (atomicTupleName n q ∈ᴮ W)) ≤
        atomicTupleName n u =ᴮ atomicTupleName n q :=
      recordRestore_tuple_congr n u q (fun i => heq.trans (namedTrainingArrayGraph_component_eq u q i))
    exact le_inf inf_le_left (bSet.mem_congr (bSet.bv_symm hq) bSet.bv_refl (inf_le_right.trans inf_le_right))
  · exact le_iSup_of_le u (le_inf inf_le_left (le_inf (inf_le_left.trans he) inf_le_right))

private theorem trainingArrayRestore_congr {D : B} (n : ℕ) (X : bSet B) {W V : bSet B}
    (he : D ≤ W =ᴮ V) : D ≤ trainingArrayRestore n X W =ᴮ trainingArrayRestore n X V := by
  apply namedEvent_eq_of_mem
  intro s
  obtain ⟨u,_,_,hu⟩ := trainingArrayRestore_lookup n X s
  rw [hu,hu]
  apply le_antisymm
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr bSet.bv_refl (inf_le_left.trans he) (inf_le_right.trans inf_le_right)))
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans he)) (inf_le_right.trans inf_le_right)))

private theorem trainingArrayRestore_pullback {D : B} (n : ℕ) (X C : bSet B)
    (hC : D ≤ C ⊆ᴮ namedIidTrainingTuple X n) :
    D ≤ trainingArrayRestore n X (namedTrainingArrayPullback n X C) =ᴮ C := by
  apply namedEvent_eq_of_mem
  intro s
  obtain ⟨u,hU,hs,hu⟩ := trainingArrayRestore_lookup n X s
  rw [hu,namedTrainingArrayPullback_mem_tuple]
  exact le_antisymm
    (le_inf inf_le_left (bSet.mem_congr (bSet.bv_symm (inf_le_right.trans (inf_le_left.trans hs))) bSet.bv_refl
      (inf_le_right.trans (inf_le_right.trans inf_le_right))))
    (by
      have hS : D ⊓ (s ∈ᴮ C) ≤ s ∈ᴮ namedIidTrainingTuple X n :=
        bSet.mem_of_mem_subset (inf_le_left.trans hC) inf_le_right
      exact le_inf inf_le_left (le_inf hS (le_inf (hS.trans hU)
        (bSet.mem_congr (hS.trans hs) bSet.bv_refl inf_le_right))))

private theorem trainingArrayRestore_cylinder (n : ℕ) (X : bSet B) (E : Fin n → bSet B) :
    (⊤ : B) ≤ trainingArrayRestore n X (namedIidCylinderEvent n (namedIidCarrier n X) E) =ᴮ
      namedTrainingCoordinateCylinder n X E := by
  apply namedEvent_eq_of_mem
  intro s
  obtain ⟨u,hU,hs,hu⟩ := trainingArrayRestore_lookup n X s
  rw [hu,namedIidCylinderEvent,namedRelativeInter_mem,namedIidCylinder_mem_tuple]
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    apply bSet.mem_congr (bSet.bv_symm (inf_le_right.trans (inf_le_left.trans hs))) bSet.bv_refl
    rw [namedTrainingCoordinateCylinder_array]
    exact le_inf (bSet.mem_congr (inf_le_right.trans (inf_le_left.trans hs)) bSet.bv_refl
      (inf_le_right.trans inf_le_left)) (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  · refine le_inf inf_le_left ?_
    have hS : (⊤ : B) ⊓ (s ∈ᴮ namedTrainingCoordinateCylinder n X E) ≤ s ∈ᴮ namedIidTrainingTuple X n :=
      inf_le_right.trans ((namedTrainingCoordinateCylinder_mem n X s E).le.trans inf_le_left)
    have hMem := bSet.mem_congr (hS.trans hs) bSet.bv_refl
      (inf_le_right : (⊤ : B) ⊓ (s ∈ᴮ namedTrainingCoordinateCylinder n X E) ≤ _)
    exact le_inf hS (le_inf (hS.trans hU) (le_inf (hS.trans hU)
      (hMem.trans ((namedTrainingCoordinateCylinder_array n X u E).le.trans inf_le_right))))

private theorem namedTrainingArrayPullback_cylinder (n : ℕ) (X : bSet B) (E : Fin n → bSet B) :
    (⊤ : B) ≤ namedTrainingArrayPullback n X (namedTrainingCoordinateCylinder n X E) =ᴮ
      namedIidCylinderEvent n (namedIidCarrier n X) E := by
  apply namedEvent_eq_of_mem
  intro w
  let D := w ∈ᴮ namedIidCarrier n X
  obtain ⟨v,hv,he⟩ := namedIidCylinder_exists_tuple n (fun _ => X) w (show D ≤ _ from le_rfl)
  have hLookup (P : bSet B) : (w ∈ᴮ namedTrainingArrayPullback n X P) =
      D ⊓ (namedTrainingArrayGraph v ∈ᴮ P) := by
    apply le_antisymm
    · have hD : (w ∈ᴮ namedTrainingArrayPullback n X P) ≤ D :=
        (namedTrainingArrayPullback_mem n X P w).le.trans inf_le_left
      have h := bSet.mem_congr (hD.trans he) bSet.bv_refl
        (show (w ∈ᴮ namedTrainingArrayPullback n X P) ≤ _ from le_rfl)
      exact le_inf hD ((h.trans_eq (namedTrainingArrayPullback_mem_tuple n X P v)).trans inf_le_right)
    · apply bSet.mem_congr (bSet.bv_symm (inf_le_left.trans he)) bSet.bv_refl
      rw [namedTrainingArrayPullback_mem_tuple]
      exact le_inf (bSet.mem_congr (inf_le_left.trans he) bSet.bv_refl inf_le_left) inf_le_right
  rw [hLookup,namedTrainingCoordinateCylinder_array,namedIidCylinderEvent,namedRelativeInter_mem]
  have hTyped := namedTrainingArrayGraph_typed v hv
  apply le_antisymm
  · refine le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (le_inf (inf_le_right.trans inf_le_left) ?_))
    apply bSet.mem_congr (bSet.bv_symm (inf_le_right.trans (inf_le_left.trans he))) bSet.bv_refl
    rw [namedIidCylinder_mem_tuple]
    exact inf_le_right.trans (inf_le_right.trans inf_le_right)
  · refine le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left) (le_inf
      (inf_le_right.trans (inf_le_left.trans hTyped)) ?_))
    have h : (⊤ : B) ⊓ (D ⊓ (D ⊓ (w ∈ᴮ namedIidCylinder n E))) ≤
        atomicTupleName n v ∈ᴮ namedIidCylinder n E :=
      bSet.mem_congr (inf_le_right.trans (inf_le_left.trans he)) bSet.bv_refl
        (inf_le_right.trans (inf_le_right.trans inf_le_right))
    exact h.trans_eq (namedIidCylinder_mem_tuple n E v)

private theorem trainingArrayRestore_empty (n : ℕ) (X : bSet B) :
    (⊤ : B) ≤ trainingArrayRestore n X ∅ =ᴮ (∅ : bSet B) := by
  apply namedEvent_eq_of_mem
  intro s
  obtain ⟨u,_,_,hu⟩ := trainingArrayRestore_lookup n X s
  have hm (x : bSet B) : (x ∈ᴮ (∅ : bSet B)) = (⊥ : B) :=
    le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le
  rw [hu,hm (atomicTupleName n u),hm s,inf_bot_eq]

private theorem trainingArrayRestore_complement (n : ℕ) (X W : bSet B) :
    (⊤ : B) ≤ trainingArrayRestore n X (namedRelativeComplement (namedIidCarrier n X) W) =ᴮ
      namedRelativeComplement (namedIidTrainingTuple X n) (trainingArrayRestore n X W) := by
  apply namedEvent_eq_of_mem
  intro s
  obtain ⟨u,ht,_,hu⟩ := trainingArrayRestore_lookup n X s
  simp only [top_inf_eq,hu,namedRelativeComplement_mem]
  rw [← inf_assoc,inf_eq_left.mpr ht,compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]

private theorem trainingArrayRestore_indexedUnion (n : ℕ) (X : bSet B) (E : ℕ → bSet B) :
    (⊤ : B) ≤ trainingArrayRestore n X (namedIndexedUnion E) =ᴮ
      namedIndexedUnion (fun i => trainingArrayRestore n X (E i)) := by
  apply namedEvent_eq_of_mem
  intro s
  obtain ⟨u,_,_,hu⟩ := trainingArrayRestore_lookup n X s
  simp only [top_inf_eq,namedIndexedUnion_mem,hu]
  rw [inf_iSup_eq']

private def trainingRestoreFamily (n : ℕ) (X G : bSet B) : bSet B :=
  let U := bSet.bv_powerset (namedIidCarrier n X)
  bSet.subset.mk (u := U) (fun i => trainingArrayRestore n X (U.func i) ∈ᴮ G)

private theorem trainingRestoreFamily_mem (n : ℕ) (X G W : bSet B) :
    (W ∈ᴮ trainingRestoreFamily n X G) =
      (W ∈ᴮ bSet.bv_powerset (namedIidCarrier n X)) ⊓ (trainingArrayRestore n X W ∈ᴮ G) :=
  comprehension_mem_value _ _ (bSet.B_ext_term _ _ bSet.B_ext_mem_left
    (fun h => trainingArrayRestore_congr n X h)) W

private theorem trainingRestore_complementValue_eq {D : B} {S U V : bSet B}
    (hV : D ≤ relativeComplementValue S U V) : D ≤ V =ᴮ namedRelativeComplement S U := by
  apply bSet.subset_ext
  · apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem]
    have hS : D ⊓ (z ∈ᴮ V) ≤ z ∈ᴮ S :=
      bSet.mem_of_mem_subset (inf_le_left.trans (hV.trans inf_le_left)) inf_le_right
    have h := (le_inf (inf_le_left.trans (hV.trans (inf_le_right.trans (iInf_le _ z)))) hS).trans bv_imp_elim
    exact le_inf hS ((le_inf (h.trans biimp_mp) inf_le_right).trans bv_imp_elim)
  · apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem]
    have hS : D ⊓ ((z ∈ᴮ S) ⊓ (z ∈ᴮ U)ᶜ) ≤ z ∈ᴮ S := inf_le_right.trans inf_le_left
    have h := (le_inf (inf_le_left.trans (hV.trans (inf_le_right.trans (iInf_le _ z)))) hS).trans bv_imp_elim
    exact (le_inf (h.trans biimp_mpr) (inf_le_right.trans inf_le_right)).trans bv_imp_elim

private theorem trainingRestoreFamily_sigma {Γ : B} (n : ℕ) (X G : bSet B)
    (hG : Γ ≤ sigmaFamilyValue (namedIidTrainingTuple X n) G) :
    Γ ≤ sigmaFamilyValue (namedIidCarrier n X) (trainingRestoreFamily n X G) := by
  let Z := namedIidCarrier n X
  let S := namedIidTrainingTuple X n
  let V := trainingRestoreFamily n X G
  let R := trainingArrayRestore n X
  have he (U : bSet B) : (U ∈ᴮ V) = (U ∈ᴮ bSet.bv_powerset Z) ⊓ (R U ∈ᴮ G) :=
    trainingRestoreFamily_mem n X G U
  refine le_inf (le_inf (le_inf bSet.subset.mk_subset ?_) ?_) ?_
  · rw [he ∅]
    exact le_inf (bSet.bv_powerset_spec.mp bSet.empty_subset)
      (bSet.mem_congr (bSet.bv_symm (le_top.trans (trainingArrayRestore_empty n X))) bSet.bv_refl
        (hG.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
  · apply le_iInf
    intro U
    apply le_iInf
    intro W
    rw [← _root_.deduction]
    let D := Γ ⊓ ((U ∈ᴮ V) ⊓ relativeComplementValue Z U W)
    have hW : D ≤ relativeComplementValue Z U W := inf_le_right.trans inf_le_right
    have hU : D ≤ R U ∈ᴮ G :=
      ((inf_le_right.trans inf_le_left : D ≤ U ∈ᴮ V).trans_eq (he U)).trans inf_le_right
    have hEq : D ≤ R W =ᴮ namedRelativeComplement S (R U) :=
      bSet.bv_trans (trainingArrayRestore_congr n X (trainingRestore_complementValue_eq hW))
        (le_top.trans (trainingArrayRestore_complement n X U))
    rw [he W]
    exact le_inf (bSet.bv_powerset_spec.mp (hW.trans inf_le_left))
      (bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl (namedRelativeComplement_sigma (inf_le_left.trans hG) hU))
  · apply le_iInf
    intro f
    apply le_iInf
    intro W
    rw [← _root_.deduction]
    let D := Γ ⊓ (bSet.is_func' bSet.omega V f ⊓ seqUnionValue V f W)
    have hF : D ≤ bSet.is_func' bSet.omega V f := inf_le_right.trans inf_le_left
    have hU : D ≤ seqUnionValue V f W := inf_le_right.trans inf_le_right
    obtain ⟨E,hE⟩ := read_named_sequence hF
    have hE' (i : ℕ) : D ≤ (E i ∈ᴮ bSet.bv_powerset Z) ⊓ (R (E i) ∈ᴮ G) :=
      ((hE i).trans inf_le_left).trans_eq (he _)
    have hUe := namedSeqUnion_lookup E hE hF hU
    have hUS : D ≤ W ⊆ᴮ Z := by
      apply namedEvent_subset_of_mem
      intro z
      have hz := bSet.mem_congr bSet.bv_refl (inf_le_left.trans hUe)
        (inf_le_right : D ⊓ (z ∈ᴮ W) ≤ z ∈ᴮ W)
      rw [namedIndexedUnion_mem] at hz
      refine (le_inf inf_le_left hz).trans ?_
      rw [inf_iSup_eq']
      exact iSup_le fun i => bSet.mem_of_mem_subset (inf_le_left.trans (bSet.bv_powerset_spec.mpr
        ((hE' i).trans inf_le_left))) inf_le_right
    have hePU : D ≤ R W =ᴮ namedIndexedUnion (fun i => R (E i)) :=
      bSet.bv_trans (trainingArrayRestore_congr n X hUe)
        (le_top.trans (trainingArrayRestore_indexedUnion n X E))
    rw [he W]
    exact le_inf (bSet.bv_powerset_spec.mp hUS)
      (bSet.mem_congr (bSet.bv_symm hePU) bSet.bv_refl
        (namedIndexedUnion_sigma (fun i => R (E i)) (inf_le_left.trans hG) (fun i => (hE' i).trans inf_le_right)))

/-- The native law's transported Borel algebra equals the literal first-order
cylinder-generated family. This also handles a zero-length record. -/
theorem namedTrainingGraphBorel_eq_generatedCylinders (n : ℕ) (X σ : bSet B) :
    (⊤ : B) ≤ namedTrainingGraphBorel n X σ =ᴮ
      generatedBorelName (namedIidTrainingTuple X n) (namedTrainingBorelGenerators n X σ) := by
  let S := namedIidTrainingTuple X n
  let Z := namedIidCarrier n X
  let F := namedTrainingBorelGenerators n X σ
  let J := generatedBorelName S F
  let K := namedIidCylinderGenerators n Z σ
  let R := trainingRestoreFamily n X J
  have hGen : (⊤ : B) ≤ F ⊆ᴮ J := generatedBorelName_contains bSet.subset.mk_subset
  have hSub : (⊤ : B) ≤ K ⊆ᴮ R := by
    apply namedEvent_subset_of_mem
    intro W
    rw [trainingRestoreFamily_mem,nestedTrainingGenerators_mem]
    refine le_inf (inf_le_right.trans inf_le_left) ?_
    unfold iidCylinderGeneratorValue
    simp only [inf_iSup_eq']
    apply iSup_le
    intro E
    rw [← inf_assoc]
    let D := ((⊤ : B) ⊓ (W ∈ᴮ bSet.bv_powerset Z)) ⊓
      ((⨅ i, E i ∈ᴮ σ) ⊓ (W =ᴮ namedIidCylinderEvent n Z E))
    have he : D ≤ trainingArrayRestore n X W =ᴮ namedTrainingCoordinateCylinder n X E :=
      bSet.bv_trans (trainingArrayRestore_congr n X (inf_le_right.trans inf_le_right))
        (le_top.trans (trainingArrayRestore_cylinder n X E))
    have hF : D ≤ namedTrainingCoordinateCylinder n X E ∈ᴮ F :=
      (le_iSup_of_le E (le_inf (inf_le_right.trans inf_le_left) bSet.bv_refl)).trans_eq
        (namedTrainingBorelGenerators_mem n X σ _).symm
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (bSet.mem_of_mem_subset (le_top.trans hGen) hF)
  have hR : (⊤ : B) ≤ sigmaFamilyValue Z R :=
    trainingRestoreFamily_sigma n X J (generatedBorelName_sigmaFamily _ _)
  apply bSet.subset_ext
  · apply namedEvent_subset_of_mem
    intro C
    rw [namedTrainingGraphBorel_mem]
    let D := (⊤ : B) ⊓ ((C ∈ᴮ bSet.bv_powerset S) ⊓
      (namedTrainingArrayPullback n X C ∈ᴮ namedIidCylinderSigma n Z σ))
    have hIn := bSet.mem_of_mem_subset (le_top.trans (generatedBorelName_minimal hSub hR))
      (inf_le_right.trans inf_le_right : D ≤ namedTrainingArrayPullback n X C ∈ᴮ namedIidCylinderSigma n Z σ)
    have hJ := (hIn.trans_eq (trainingRestoreFamily_mem n X J _)).trans inf_le_right
    have he := trainingArrayRestore_pullback n X C (bSet.bv_powerset_spec.mpr
      (inf_le_right.trans inf_le_left : D ≤ C ∈ᴮ bSet.bv_powerset S))
    exact bSet.mem_congr he bSet.bv_refl hJ
  · apply generatedBorelName_minimal _ (namedTrainingGraphBorel_sigma n X σ)
    apply namedEvent_subset_of_mem
    intro C
    rw [namedTrainingBorelGenerators_mem,namedTrainingGraphBorel_mem]
    unfold namedTrainingBorelGeneratorValue
    rw [inf_iSup_eq']
    apply iSup_le
    intro E
    let D := (⊤ : B) ⊓ ((⨅ i, E i ∈ᴮ σ) ⊓ (C =ᴮ namedTrainingCoordinateCylinder n X E))
    have he : D ≤ namedTrainingArrayPullback n X C =ᴮ namedIidCylinderEvent n Z E :=
      bSet.bv_trans (namedTrainingArrayPullback_congr n X (inf_le_right.trans inf_le_right))
        (le_top.trans (namedTrainingArrayPullback_cylinder n X E))
    exact le_inf (bSet.mem_congr (bSet.bv_symm (inf_le_right.trans inf_le_right)) bSet.bv_refl
      (bSet.bv_powerset_spec.mp bSet.subset.mk_subset))
      (bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl
        (namedIidCylinder_mem_namedIidCylinderSigma n _ _ _ (fun i => inf_le_right.trans (inf_le_left.trans (iInf_le _ i)))))

private def trainingBorelGeneratorFamilyFormula : F 4 :=
  bd_all (bd_biimp (mem' (v 0) (v 1))
    (PaperFormula.instantiate namedTrainingBorelGeneratorFormula
      (.cons (v 0) (.cons (v 2) (.cons (v 3) (.cons (v 4) .nil))))))

private theorem trainingBorelGeneratorFamilyFormula_realize (n : ℕ) (X σ G : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons G (.cons (namedIidTrainingTuple X n) (.cons (bSet.of_nat n) (.cons σ .nil))))
      trainingBorelGeneratorFamilyFormula .nil = (G =ᴮ namedTrainingBorelGenerators n X σ) := by
  simp only [trainingBorelGeneratorFamilyFormula,PaperFormula.realize_instantiate,DVec.map,
    namedTrainingBorelGeneratorFormula_realize_checked,bd_biimp,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term,boolean_realize_bounded_formula,DVec.nth,V_forall,
    ← namedTrainingBorelGenerators_mem,iidStage_membership_iff_eq]

/-- Arguments are the Borel family of the training record, its carrier,
the sample size, and the Borel family of a single sample. -/
def namedTrainingBorelFormula : F 4 :=
  bd_ex (bd_and
    (PaperFormula.instantiate trainingBorelGeneratorFamilyFormula
      (.cons (v 0) (.cons (v 2) (.cons (v 3) (.cons (v 4) .nil)))))
    (PaperFormula.instantiate generatedBorelFamilyFormula (.cons (v 1) (.cons (v 2) (.cons (v 0) .nil)))))

private theorem trainingBorelGenerated_congr {Γ : B} {X F G : bSet B} (he : Γ ≤ F =ᴮ G)
    (hG : Γ ≤ G ⊆ᴮ bSet.bv_powerset X) : Γ ≤ generatedBorelName X F =ᴮ generatedBorelName X G := by
  have hf := he.trans (bSet.subset_subset_of_eq F G)
  have hF := bSet.subset_trans' (hf.trans inf_le_left) hG
  exact bSet.subset_ext
    (generatedBorelName_minimal (bSet.subset_trans' (hf.trans inf_le_left) (generatedBorelName_contains hG))
      (le_top.trans (generatedBorelName_sigmaFamily X G)))
    (generatedBorelName_minimal (bSet.subset_trans' (hf.trans inf_le_right) (generatedBorelName_contains hF))
      (le_top.trans (generatedBorelName_sigmaFamily X F)))

theorem namedTrainingBorelFormula_realize_checked (n : ℕ) (D X σ : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons D (.cons (namedIidTrainingTuple X n) (.cons (bSet.of_nat n) (.cons σ .nil))))
      namedTrainingBorelFormula .nil = (D =ᴮ namedTrainingGraphBorel n X σ) := by
  simp only [namedTrainingBorelFormula,PaperFormula.realize_instantiate,DVec.map,
    trainingBorelGeneratorFamilyFormula_realize,realize_generatedBorelFamilyFormula,generatedBorelFamilyValue_eq,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_term,DVec.nth,V_exists]
  apply le_antisymm
  · apply iSup_le
    intro G
    exact bSet.bv_trans inf_le_right (bSet.bv_trans
      (trainingBorelGenerated_congr inf_le_left bSet.subset.mk_subset)
      (bSet.bv_symm (le_top.trans (namedTrainingGraphBorel_eq_generatedCylinders n X σ))))
  · apply le_iSup_of_le (namedTrainingBorelGenerators n X σ)
    exact le_inf bSet.bv_refl (bSet.bv_trans le_rfl (le_top.trans (namedTrainingGraphBorel_eq_generatedCylinders n X σ)))

#print axioms namedTrainingGraphBorel_eq_generatedCylinders
#print axioms namedTrainingBorelFormula_realize_checked

end A4CH

