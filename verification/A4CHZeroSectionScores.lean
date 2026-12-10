import A4CHZeroMeshCells
import A4CHNamedStrictProbabilityLaw
import Mathlib.Data.Nat.Pairing

/-! A zero lower-mesh integral gives one common train-null exception
outside which each genuine test section of the null event is null. -/

open A4Borel A4BooleanReal A4CodedNull Lattice
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedScore_zero_off_trainNull {Γ : B} {S σ graph nulls : bSet B}
    (μ : NamedProbabilityCutReading Γ S σ graph nulls)
    (f : NamedUnitTrainingScore Γ S σ)
    (hZero : ∀ m : ℕ, 0 < m →
      Γ ≤ namedScoreGridSum f μ.mass m (fun j => cutMeshValue m j.val) ⊆ᴮ checkedCut 0) :
    ∃ Z : bSet B, (Γ ≤ Z ∈ᴮ nulls) ∧
      ∀ s : bSet B, (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ Z)ᶜ ≤ f.value s =ᴮ checkedCut 0 := by
  let E (m j : ℕ) := if 0 < j ∧ j ≤ m then f.meshCell m j else (∅ : bSet B)
  let W (n : ℕ) := E (Nat.unpair n).1 (Nat.unpair n).2
  let Z := namedIndexedUnion W
  have hE (m j : ℕ) : Γ ≤ E m j ∈ᴮ σ := by
    unfold E
    split_ifs
    · exact f.meshCell_measurable μ.finite.sigma m j
    · exact μ.finite.empty_mem
  have hW (n : ℕ) : Γ ≤ W n ∈ᴮ σ := hE _ _
  have hE0 (m j : ℕ) : Γ ≤ μ.mass (E m j) =ᴮ checkedCut 0 := by
    unfold E
    by_cases h : 0 < j ∧ j ≤ m
    · rw [if_pos h]
      exact namedPositiveMeshCell_null f μ.finite m j (h.1.trans_le h.2) h.1 h.2 (hZero m (h.1.trans_le h.2))
    · rw [if_neg h]
      exact μ.finite.empty
  have hZ : Γ ≤ Z ∈ᴮ σ := namedIndexedUnion_sigma W μ.finite.sigma hW
  have hZ0 : Γ ≤ μ.mass Z ⊆ᴮ checkedCut 0 := by
    apply namedMass_null_of_countable_cover μ.mass le_rfl μ.finite.sigma μ.countable W hZ hW bSet.subset_self
    intro n V hV _ hSub
    exact bSet.bv_rw'' (hE0 _ _) (μ.finite.mono hV (hW n) hSub) bSet.B_ext_subset_right
  have hZ0' := bSet.subset_ext hZ0 ((le_inf le_rfl hZ).trans (μ.finite.nonnegative _))
  have hN := (le_inf (le_inf le_rfl hZ) hZ0').trans (le_bihimp_iff.mp (μ.null_iff Z)).2
  refine ⟨Z,hN,fun s => ?_⟩
  let D := (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ Z)ᶜ
  have hΓ : D ≤ Γ := inf_le_left.trans inf_le_left
  have hs : D ≤ s ∈ᴮ S := inf_le_left.trans inf_le_right
  have hTyped : D ≤ f.value s ∈ᴮ roundedCutCarrier B := inf_le_left.trans (f.typed s)
  have hGrid (m : ℕ) (hm : 0 < m) : D ≤ (checkedCut (cutMeshValue m 1) ⊆ᴮ f.value s)ᶜ := by
    refine (le_inf le_rfl ((le_inf hΓ hs).trans (f.meshCell_cover m hm s))).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro j
    let K := D ⊓ (s ∈ᴮ f.meshCell m j.val)
    by_cases hj : j.val = 0
    · have hAt := f.meshCell_at m j.val s (inf_le_left.trans hΓ : K ≤ Γ) inf_le_right
      simpa only [hj,zero_add] using (hAt.trans inf_le_right)
    · have hJ : K ≤ s ∈ᴮ Z := by
        rw [namedIndexedUnion_mem]
        apply le_iSup_of_le (Nat.pair m j.val)
        unfold W E
        rw [Nat.unpair_pair]
        have hJ' : 0 < j.val ∧ j.val ≤ m := ⟨Nat.pos_of_ne_zero hj,Nat.le_of_lt_succ j.isLt⟩
        rw [if_pos hJ']
        exact inf_le_right
      exact ((le_inf hJ (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot).trans bot_le
  have h0 : D ≤ f.value s ⊆ᴮ checkedCut 0 := by
    apply cutSubset_of_checked (roundedCut_subset hTyped)
    intro q
    by_cases hq : q < 0
    · rw [checkedCut_mem,if_pos hq]
      exact le_top
    · rw [checkedCut_mem,if_neg hq]
      have hRound : D ⊓ (rationalTag q ∈ᴮ f.value s) ≤ ⨆ r : {r : ℚ // q < r}, rationalTag r.val ∈ᴮ f.value s :=
        deduction.mpr ((hTyped.trans_eq (roundedCutCarrier_mem _)).trans (inf_le_right.trans (iInf_le _ q)))
      refine (le_inf inf_le_left hRound).trans ?_
      rw [inf_iSup_eq']
      apply iSup_le
      intro r
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt ((le_of_not_gt hq).trans_lt r.property)
      let m := k+1
      have hmr : cutMeshValue m 1 < r.val := by simpa only [cutMeshValue,Nat.cast_one,m,Nat.cast_succ,Nat.cast_zero,zero_add] using hk
      have hBit : D ⊓ (rationalTag r.val ∈ᴮ f.value s) ≤ checkedCut (cutMeshValue m 1) ⊆ᴮ f.value s := by
        apply cutSubset_of_checked (le_top.trans (cutName_subset _))
        intro p
        change (D ⊓ (rationalTag r.val ∈ᴮ f.value s)) ⊓ (rationalTag p ∈ᴮ checkedCut (cutMeshValue m 1)) ≤ _
        rw [checkedCut_mem]
        by_cases hp : p < cutMeshValue m 1
        · rw [if_pos hp,inf_top_eq]
          exact cut_down hTyped (hp.trans hmr)
        · rw [if_neg hp,inf_bot_eq]
          exact bot_le
      exact (le_inf hBit (inf_le_left.trans (hGrid m (by omega)))).trans_eq inf_compl_eq_bot
  exact bSet.subset_ext h0 (inf_le_left.trans (f.nonnegative s))

#print axioms namedScore_zero_off_trainNull
end A4CH
