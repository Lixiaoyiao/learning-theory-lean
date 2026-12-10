import A4NamedCircleTupleReadings
import A4NamedCirclePrefixRule
import A4NamedCircleProductProbabilityData

/-! A product target can be evaluated on finitely many fixed-kind conditions.
Constant parameters can then be refined by their checked ordinal indices. -/

open LeanPapers.DirectSums.Risk A4RationalCovers Lattice Set
open scoped bSet Flypitch Classical Cardinal

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev Index := smallLebesgueCutFamily.type

private theorem iInf_fin_cons {I : Type} {r : ℕ} (f : Fin (r+1) → B I) :
    (⨅ j, f j) = f 0 ⊓ ⨅ j : Fin r, f j.succ := by
  apply le_antisymm
  · exact le_inf (iInf_le f 0) (le_iInf fun j => iInf_le f j.succ)
  · apply le_iInf
    intro j
    induction j using Fin.cases with
    | zero => exact inf_le_left
    | succ j => exact inf_le_right.trans (iInf_le _ j)

private theorem finite_choice_cover {I : Type} {r : ℕ} {J : Fin r → Type u}
    (f : ∀ j, J j → B I) :
    (⨅ j, ⨆ a, f j a) ≤ ⨆ g : (∀ j, J j), ⨅ j, f j (g j) := by
  induction r with
  | zero =>
    exact le_iSup_of_le (fun i : Fin 0 => Fin.elim0 i : ∀ i, J i) (le_iInf fun i => Fin.elim0 i)
  | succ r ih =>
    rw [iInf_fin_cons]
    refine (inf_le_inf_left _ (ih (fun (j : Fin r) => f j.succ))).trans ?_
    rw [iSup_inf_eq']
    apply iSup_le
    intro x
    rw [inf_iSup_eq']
    apply iSup_le
    intro p
    apply le_iSup_of_le (Fin.cons x p)
    rw [iInf_fin_cons]
    simp only [Fin.cons_zero,Fin.cons_succ,le_refl]

private theorem tagged_constant_mem_reflect {I : Type} (T C : Name I) {Γ : B I}
    (h : Γ ≤ tagged 0 C ∈ᴮ markedCircleTargetCarrier T) : Γ ≤ C ∈ᴮ T := by
  refine h.trans ?_
  rw [bSet.mem_unfold]
  apply iSup_le
  intro a
  cases a with
  | inl i =>
    change (T.bval i ⊓ (tagged 0 C =ᴮ tagged 0 (T.func i))) ≤ _
    have hp := (bSet.pair_eq_pair_iff.mp (inf_le_right :
      T.bval i ⊓ (tagged 0 C =ᴮ tagged 0 (T.func i)) ≤
        bSet.pair (bSet.of_nat 0) C =ᴮ bSet.pair (bSet.of_nat 0) (T.func i))).2
    exact bSet.mem_congr (bSet.bv_symm hp) bSet.bv_refl (bSet.mem_mk'' (x := T) inf_le_left)
  | inr i =>
    let S := circleParamSpace I
    change (S.bval i ⊓ (tagged 0 C =ᴮ tagged 1 (S.func i))) ≤ _
    have hp := (bSet.pair_eq_pair_iff.mp (inf_le_right :
      S.bval i ⊓ (tagged 0 C =ᴮ tagged 1 (S.func i)) ≤
        bSet.pair (bSet.of_nat 0) C =ᴮ bSet.pair (bSet.of_nat 1) (S.func i))).1
    exact (hp.trans_eq (bSet.of_nat_inj' (by decide : (0:ℕ) ≠ 1))).trans bot_le

private def rawKind (k : Bool) : ℕ := if k then 0 else 1

private theorem tagKind_cover {I : Type} {Γ : B I} (x : Name I) (hx : Γ ≤ x ∈ᴮ finiteTagCarrier I 2) :
    Γ ≤ ⨆ k : Bool, x =ᴮ bSet.of_nat (rawKind k) := by
  refine hx.trans ?_
  rw [bSet.mem_unfold]
  change (⨆ j : Fin 2, (⊤ : B I) ⊓ (x =ᴮ bSet.of_nat j.val)) ≤ _
  simp only [top_inf_eq]
  apply iSup_le
  intro j
  by_cases hj : j = 0
  · subst j
    exact le_iSup_of_le true le_rfl
  · have h1 : j = 1 := by
      apply Fin.ext
      have hz : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have hlt := j.isLt
      change j.val = 1
      omega
    subst j
    exact le_iSup_of_le false le_rfl

set_option maxHeartbeats 1700000 in
/-- Resolve finitely many target kinds with one common tuple of typed circle
parameters. The conditions are disjoint and cover the supplied condition. -/
theorem markedCircleProduct_target_kind_partition {I : Type} {Γ : B I} (T : Name I) (r : ℕ) (t : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I)
    (ht : Γ ≤ t ∈ᴮ circleTupleCarrier (markedCircleTargetCarrier T) r) :
    ∃ point : Fin r → Name I, ∃ guard : (Fin r → Bool) → B I,
      (∀ i, Γ ≤ point i ∈ᴮ circleParamSpace I) ∧
      Γ = (⨆ kind, guard kind) ∧
      (∀ kind other, kind ≠ other → Disjoint (guard kind) (guard other)) ∧
      ∀ kind, (guard kind ≤ Γ) ∧
        (guard kind ≤ t =ᴮ circleTupleName r (fun i => circleTargetName (kind i) (point i))) ∧
        ∀ i, kind i = true → guard kind ≤ point i ∈ᴮ T := by
  obtain ⟨row,hRow,hRows⟩ := circleTupleName_exists (markedCircleTargetCarrier T) r t ht
  have hSplit (i : Fin r) : ∃ tag param : Name I, (Γ ≤ tag ∈ᴮ finiteTagCarrier I 2) ∧
      (Γ ≤ param ∈ᴮ circleParamSpace I) ∧ Γ ≤ row i =ᴮ bSet.pair tag param := by
    obtain ⟨tag,hTag,param,hParam,hEq⟩ :=
      bSet.mem_prod_iff₂.mp ((hRows i).trans (markedCircleTarget_mem_tagProduct T (row i) hT))
    exact ⟨tag,param,hTag,hParam,hEq⟩
  choose tag param hTag hParam hEq using hSplit
  let f (i : Fin r) (k : Bool) := (tag i =ᴮ bSet.of_nat (rawKind k))
  let guard (kind : Fin r → Bool) := Γ ⊓ ⨅ i, f i (kind i)
  refine ⟨param,guard,hParam,?_,?_,?_⟩
  · apply le_antisymm _ (iSup_le fun _ => inf_le_left)
    have hAll : Γ ≤ ⨅ i, ⨆ k : Bool, f i k := le_iInf (fun i => tagKind_cover _ (hTag i))
    refine (le_inf le_rfl (hAll.trans (finite_choice_cover f))).trans ?_
    rw [inf_iSup_eq']
  · intro kind other hne
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => hne (funext h))
    apply disjoint_iff_inf_le.mpr
    let Δ := guard kind ⊓ guard other
    have hk : Δ ≤ tag i =ᴮ bSet.of_nat (rawKind (kind i)) :=
      inf_le_left.trans (inf_le_right.trans (iInf_le (fun j => f j (kind j)) i))
    have ho : Δ ≤ tag i =ᴮ bSet.of_nat (rawKind (other i)) :=
      inf_le_right.trans (inf_le_right.trans (iInf_le (fun j => f j (other j)) i))
    have hDistinct : rawKind (kind i) ≠ rawKind (other i) := by
      cases hki : kind i <;> cases hoi : other i <;> simp [hki,hoi,rawKind] at hi ⊢
    exact ((bSet.bv_trans (bSet.bv_symm hk) ho).trans_eq (bSet.of_nat_inj' hDistinct)).trans bot_le
  · intro kind
    have hG : guard kind ≤ Γ := inf_le_left
    have hE (i : Fin r) : guard kind ≤ row i =ᴮ circleTargetName (kind i) (param i) :=
      bSet.bv_trans (hG.trans (hEq i))
        (bSet.pair_congr (inf_le_right.trans (iInf_le (fun j => f j (kind j)) i)) bSet.bv_refl)
    refine ⟨hG,bSet.bv_trans (hG.trans hRow) (circleTupleName_congr r _ _ hE),?_⟩
    intro i hi
    apply tagged_constant_mem_reflect T (param i)
    exact bSet.mem_congr (by simpa only [circleTargetName,hi,if_true] using hE i) bSet.bv_refl (hG.trans (hRows i))

/-- For a fixed target kind vector, resolve every constant's parameter to
a checked index of the small family on a covering refinement. -/
theorem markedCircleProduct_target_rank_partition {Γ : B Coordinates} {r : ℕ}
    (kind : Fin r → Bool) (point : Fin r → Name Coordinates)
    (hT : ∀ i, kind i = true → Γ ≤ point i ∈ᴮ smallLebesgueCutFamily) :
    ∃ guard : (Fin r → Index) → B Coordinates,
      Γ = (⨆ idx, guard idx) ∧
      ∀ idx, (guard idx ≤ Γ) ∧
        ∀ i, kind i = true → guard idx ≤ point i =ᴮ smallLebesgueCutFamily.func (idx i) := by
  obtain ⟨dummy,_,_,_⟩ := smallLebesgueCutFamily_has_fresh_entry ∅ Set.countable_empty
  let f (i : Fin r) (a : Index) := if kind i then (point i =ᴮ smallLebesgueCutFamily.func a) else ⊤
  let guard (idx : Fin r → Index) := Γ ⊓ ⨅ i, f i (idx i)
  have hCover (i : Fin r) : Γ ≤ ⨆ a : Index, f i a := by
    by_cases hi : kind i = true
    · have h := hT i hi
      rw [bSet.mem_unfold] at h
      change Γ ≤ ⨆ a : Index, (⊤ : B Coordinates) ⊓ (point i =ᴮ smallLebesgueCutFamily.func a) at h
      simpa only [f,hi,if_true,top_inf_eq] using h
    · exact le_iSup_of_le dummy (by simp [f,hi])
  refine ⟨guard,?_,?_⟩
  · apply le_antisymm _ (iSup_le fun _ => inf_le_left)
    refine (le_inf le_rfl ((le_iInf hCover).trans (finite_choice_cover f))).trans ?_
    rw [inf_iSup_eq']
  · intro idx
    refine ⟨inf_le_left,fun i hi => ?_⟩
    have h : guard idx ≤ f i (idx i) := inf_le_right.trans (iInf_le (fun j => f j (idx j)) i)
    simpa only [f,hi,if_true] using h

theorem markedCircleProduct_largest_constant {r : ℕ} (kind : Fin r → Bool) (idx : Fin r → Index)
    (h : ∃ j, kind j = true) :
    ∃ j, kind j = true ∧ ∀ i, kind i = true → smallLebesgueCutRank (idx i) ≤ smallLebesgueCutRank (idx j) := by
  let F := Finset.univ.filter (fun i : Fin r => kind i = true)
  have hF : F.Nonempty := by
    obtain ⟨j,hj⟩ := h
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨j,hj,hMax⟩ := F.exists_max_image (fun i => smallLebesgueCutRank (idx i)) hF
  exact ⟨j,(Finset.mem_filter.mp hj).2,fun i hi => hMax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩

#print axioms markedCircleProduct_target_kind_partition
#print axioms markedCircleProduct_target_rank_partition
#print axioms markedCircleProduct_largest_constant

end A4MarkedCircle
