import A4CHNamedLayerPartition
import A4CHNamedScoreRefinement
import A4CHNamedCutSlack
import A4CHNamedBayesOuterMesh

/-! The internal strict-layer integral lies between the two score grids
used by the literal risk sentence. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedCutSlackLE_of_subset_add_checked {G : B} {C D : bSet B} {δ : ℚ}
    (ht : G ≤ D ∈ᴮ roundedCutCarrier B)
    (h : G ≤ C ⊆ᴮ addCut D (checkedCut δ)) : NamedCutSlackLE G C D δ := by
  intro q
  have hAt := bSet.mem_of_mem_subset (inf_le_left.trans h)
    (inf_le_right : G ⊓ (rationalTag q ∈ᴮ C) ≤ rationalTag q ∈ᴮ C)
  refine (le_inf inf_le_left hAt).trans ?_
  rw [addCut_mem,inf_iSup_eq']
  apply iSup_le
  rintro ⟨⟨a,b⟩,hab⟩
  by_cases hb : b < δ
  · exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (cut_down ht (by linarith))
  · simp only [checkedCut_mem,if_neg hb,inf_bot_eq]
    exact bot_le

theorem namedWeightedPartition_compare {Γ : B} {X σ : bSet B} {μ : bSet B → bSet B}
    (law : NamedFiniteCutLaw Γ X σ μ) {I : Type} [Fintype I]
    (P : I → bSet B) (a b : I → ℚ)
    (hP : ∀ i, Γ ≤ P i ∈ᴮ σ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hPoint : ∀ i z, Γ ⊓ (z ∈ᴮ P i) ≤ checkedCut (a i) ⊆ᴮ checkedCut (b i)) :
    Γ ≤ finiteWeightedCut a (fun i => μ (P i)) ⊆ᴮ finiteWeightedCut b (fun i => μ (P i)) := by
  apply finiteCutSum_mono
  intro j
  let i := (Fintype.equivFin I).symm j
  have ht : Γ ≤ μ (P i) ∈ᴮ roundedCutCarrier B := (le_inf le_rfl (hP i)).trans (law.typed _)
  have hn : Γ ≤ checkedCut 0 ⊆ᴮ μ (P i) := (le_inf le_rfl (hP i)).trans (law.nonnegative _)
  by_cases h : a i ≤ b i
  · exact scaleCut_coeff_le_of_nonnegative ht hn (ha i) h
  · have he : Γ ≤ P i =ᴮ (∅ : bSet B) := by
      apply bSet.subset_ext
      · apply namedEvent_subset_of_mem
        intro z
        exact ((hPoint i z).trans_eq ((checkedCut_subset_checked _ _).trans (if_neg h))).trans bot_le
      · exact bSet.empty_subset
    have hz := bSet.bv_trans ((le_inf le_rfl he).trans (law.congr _ _)) law.empty
    have hscale (r : ℚ) (hr : 0 ≤ r) : Γ ≤ scaleCut r (μ (P i)) =ᴮ checkedCut 0 :=
      bSet.bv_trans (scaleCut_congr r hz) (le_top.trans ((scaleCut_checked _ _ hr).trans_eq (by rw [mul_zero])))
    have heq := bSet.bv_trans (hscale (a i) (ha i)) (bSet.bv_symm (hscale (b i) (hb i)))
    exact bSet.bv_rw'' heq bSet.subset_self bSet.B_ext_subset_right

namespace NamedUnitTrainingScore
variable {Γ : B} {X σ : bSet B}

set_option maxHeartbeats 2900000 in
/-- Comparison of a fixed half-open mesh with arbitrarily fine strict
layer sums, using their common measurable Boolean partition. -/
theorem strictLayerSum_grid_bounds (f : NamedUnitTrainingScore Γ X σ) {μ : bSet B → bSet B}
    (law : NamedFiniteCutLaw Γ X σ μ) (one : Γ ≤ μ X =ᴮ checkedCut 1)
    (m : ℕ) (hm : 0 < m) (n : ℕ) :
    Γ ≤ (namedScoreGridSum f μ m (fun j => cutMeshValue m j.val) ⊆ᴮ
      addCut (f.strictLayerSum μ n) (checkedCut (1 / (n+1 : ℕ)))) ⊓
      (f.strictLayerSum μ n ⊆ᴮ namedScoreGridSum f μ m (fun j => cutMeshValue m (j.val+1))) := by
  let d := n+1
  let δ : ℚ := 1/d
  let I := Fin d ⊕ Fin (m+1)
  let events : I → bSet B := Sum.elim (fun j => f.strictSuperlevel (cutMeshValue d (j.val+1)))
    (fun j => f.meshCell m j.val)
  let K := I → Bool
  let P := namedFiniteBooleanCell X events
  let M (p : K) := μ (P p)
  let a (p : K) : ℚ := ∑ i : Fin d, if p (.inl i) then δ else 0
  let w₀ (j : Fin (m+1)) := cutMeshValue m j.val
  let w₁ (j : Fin (m+1)) := cutMeshValue m (j.val+1)
  let coeff (w : Fin (m+1) → ℚ) (p : K) := ∑ j, if p (.inr j) then w j else 0
  have hδ : 0 ≤ δ := by positivity
  have ha (p : K) : 0 ≤ a p := Finset.sum_nonneg (fun i _ => by split <;> simp [hδ])
  have hW₀ (j) : 0 ≤ w₀ j := by unfold w₀ cutMeshValue; positivity
  have hW₁ (j) : 0 ≤ w₁ j := by unfold w₁ cutMeshValue; positivity
  have hE (i : I) : Γ ≤ events i ∈ᴮ σ := by
    cases i with
    | inl j => exact f.strictSuperlevel_measurable _ law.sigma
    | inr j => exact f.meshCell_measurable law.sigma _ _
  have hP (p : K) : Γ ≤ P p ∈ᴮ σ := namedFiniteBooleanCell_sigma _ _ law.sigma hE
  have hCover (z : bSet B) : Γ ⊓ (z ∈ᴮ X) ≤ ⨆ p : K, z ∈ᴮ P p :=
    inf_le_right.trans_eq (namedFiniteBooleanCell_cover X events z)
  have hDisj (p q : K) (h : p ≠ q) : Γ ≤ namedDisjointValue (P p) (P q) :=
    le_top.trans (namedFiniteBooleanCell_disjoint _ _ h)
  have hAt (p : K) (z : bSet B) (i : I) :
      Γ ⊓ (z ∈ᴮ P p) ≤ if p i then (z ∈ᴮ events i) else (z ∈ᴮ events i)ᶜ :=
    (inf_le_right.trans_eq (namedFiniteBooleanCell_mem X events p z)).trans (inf_le_right.trans (iInf_le _ i))
  have hX (p : K) (z : bSet B) : Γ ⊓ (z ∈ᴮ P p) ≤ z ∈ᴮ X :=
    (inf_le_right.trans_eq (namedFiniteBooleanCell_mem X events p z)).trans inf_le_left
  have hM (p : K) : Γ ≤ M p ∈ᴮ roundedCutCarrier B := (le_inf le_rfl (hP p)).trans (law.typed _)
  have hL : Γ ≤ f.strictLayerSum μ n =ᴮ finiteWeightedCut a M :=
    f.strictLayerSum_eq_on_partition law P n (fun j p => p (.inl j)) hP hCover hDisj
      (fun j p z => hAt p z (.inl j))
  have hG (w : Fin (m+1) → ℚ) (hw : ∀ j, 0 ≤ w j) :
      Γ ≤ namedScoreGridSum f μ m w =ᴮ finiteWeightedCut (coeff w) M := by
    let v (j : Fin (m+1)) (p : K) : ℚ := if p (.inr j) then 1 else 0
    have hV (j : Fin (m+1)) : Γ ≤ μ (f.meshCell m j.val) =ᴮ finiteWeightedCut (v j) M := by
      have he := namedPartition_event_eq_mask P (fun p => p (.inr j)) (le_top.trans (f.meshCell_subset m j.val))
        hCover (fun p z => hAt p z (.inr j))
      exact bSet.bv_trans ((le_inf le_rfl he).trans (law.congr _ _))
        (namedFiniteCutLaw_union_mask law P (fun p => p (.inr j)) hP hDisj)
    have hC : (fun p : K => ∑ j, w j * v j p) = coeff w := by
      funext p
      apply Finset.sum_congr rfl
      intro j _
      unfold v
      split <;> simp
    exact bSet.bv_trans (finiteWeightedCut_congr _ _ _ hV)
      ((finiteWeightedCut_compose w v M hw (fun j p => by unfold v; split <;> norm_num) hM).trans_eq (by rw [hC]))
  have hUnit : Γ ≤ finiteWeightedCut (fun _ : K => 1) M =ᴮ checkedCut 1 := by
    have hx := namedPartition_event_eq_mask (U := X) P (fun _ => true) bSet.subset_self hCover
      (fun p z => by simpa only [if_true] using hX p z)
    have hMass := bSet.bv_trans ((le_inf le_rfl hx).trans (law.congr _ _))
      (namedFiniteCutLaw_union_mask law P (fun _ => true) hP hDisj)
    exact bSet.bv_trans (bSet.bv_symm (by simpa using hMass)) one
  have hSlack : Γ ≤ finiteWeightedCut (fun p => a p+δ) M =ᴮ
      addCut (f.strictLayerSum μ n) (checkedCut δ) := by
    have hR := bSet.bv_trans (finiteWeightedCut_uniform δ M hδ hM)
      (bSet.bv_trans (scaleCut_congr δ hUnit)
        (le_top.trans ((scaleCut_checked δ 1 hδ).trans_eq (by rw [mul_one]))))
    exact bSet.bv_trans (finiteWeightedCut_add_coefficients a (fun _ => δ) M ha (fun _ => hδ) hM)
      (addCut_congr (bSet.bv_symm hL) hR)
  have hCmp (p : K) (z : bSet B) :
      Γ ⊓ (z ∈ᴮ P p) ≤ (checkedCut (coeff w₀ p) ⊆ᴮ checkedCut (a p+δ)) ⊓
        (checkedCut (a p) ⊆ᴮ checkedCut (coeff w₁ p)) := by
    let D := Γ ⊓ (z ∈ᴮ P p)
    have hD : D ≤ Γ ⊓ (z ∈ᴮ X) := le_inf inf_le_left (hX p z)
    have hBits (j : Fin d) : D ≤ if p (.inl j) then (rationalTag (cutMeshValue d (j.val+1)) ∈ᴮ f.value z)
        else (rationalTag (cutMeshValue d (j.val+1)) ∈ᴮ f.value z)ᶜ := by
      have he := f.strictSuperlevel_mem (cutMeshValue d (j.val+1)) z
      have hh := hAt p z (.inl j)
      by_cases hh' : p (.inl j) = true
      · simp only [hh',if_true] at hh ⊢
        exact ((le_inf hD hh).trans_eq he).trans inf_le_right
      · simp only [hh'] at hh ⊢
        apply le_compl_iff_disjoint_right.mpr
        apply disjoint_iff_inf_le.mpr
        have hBoth := ((le_inf (inf_le_left.trans hD) inf_le_right).trans_eq he.symm).trans inf_le_right
        exact (le_inf hBoth (inf_le_left.trans hh)).trans inf_compl_eq_bot.le
    have hc := namedStrictMask_brackets (Nat.succ_pos _) (hD.trans (f.typed z)) (hD.trans (f.nonnegative z))
      (hD.trans (f.bounded z)) (fun j => p (.inl j)) hBits
    have hCv : D ≤ ⨆ j : Fin (m+1), z ∈ᴮ f.meshCell m j.val :=
      hD.trans (f.meshCell_cover m hm z)
    refine (le_inf le_rfl hCv).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro j
    let Q := D ⊓ (z ∈ᴮ f.meshCell m j.val)
    by_cases hJ : p (.inr j) = true
    · by_cases hOther : ∃ k : Fin (m+1), k ≠ j ∧ p (.inr k) = true
      · obtain ⟨k,hkj,hK⟩ := hOther
        have hkm : Q ≤ z ∈ᴮ f.meshCell m k.val :=
          inf_le_left.trans (by simpa only [hK,if_true] using hAt p z (.inr k))
        have hz : Q ≤ ⊥ := (le_inf
          (inf_le_left.trans (inf_le_left.trans ((f.meshCell_disjoint m hm (fun h => hkj (Fin.ext h))).trans (iInf_le _ z))))
          (le_inf hkm inf_le_right)).trans bv_imp_elim
        exact hz.trans bot_le
      · have he (w : Fin (m+1) → ℚ) : coeff w p = w j := by
          unfold coeff
          rw [Finset.sum_eq_single j]
          · simp [hJ]
          · intro k _ hkj
            simp [show p (.inr k) ≠ true from fun h => hOther ⟨k,hkj,h⟩]
          · simp
        rw [he,he]
        have hAtJ := f.meshCell_at m j.val z (inf_le_left.trans inf_le_left : Q ≤ Γ) (inf_le_right : Q ≤ _)
        have hUp : Q ≤ f.value z ⊆ᴮ checkedCut (w₁ j) :=
          (le_inf (inf_le_left.trans hD) (hAtJ.trans inf_le_right)).trans
            (cut_upper_on_not_lower (f.typed z) (w₁ j))
        exact le_inf (bSet.subset_trans' (hAtJ.trans inf_le_left) (inf_le_left.trans (hc.trans inf_le_right)))
          (bSet.subset_trans' (inf_le_left.trans (hc.trans inf_le_left)) hUp)
    · have hn : Q ≤ (z ∈ᴮ f.meshCell m j.val)ᶜ :=
        inf_le_left.trans (by simpa only [hJ,if_false] using hAt p z (.inr j))
      exact ((le_inf inf_le_right hn).trans inf_compl_eq_bot.le).trans bot_le
  have hC₀ (p : K) : 0 ≤ coeff w₀ p := Finset.sum_nonneg (fun j _ => by split <;> simp [hW₀])
  have hC₁ (p : K) : 0 ≤ coeff w₁ p := Finset.sum_nonneg (fun j _ => by split <;> simp [hW₁])
  have hLow := namedWeightedPartition_compare law P (coeff w₀) (fun p => a p+δ) hP hC₀
    (fun p => add_nonneg (ha p) hδ) (fun p z => (hCmp p z).trans inf_le_left)
  have hHigh := namedWeightedPartition_compare law P a (coeff w₁) hP ha hC₁
    (fun p z => (hCmp p z).trans inf_le_right)
  exact le_inf (bSet.bv_rw'' hSlack (bSet.bv_rw'' (bSet.bv_symm (hG w₀ hW₀)) hLow bSet.B_ext_subset_left)
      bSet.B_ext_subset_right)
    (bSet.bv_rw'' (bSet.bv_symm (hG w₁ hW₁)) (bSet.bv_rw'' (bSet.bv_symm hL) hHigh bSet.B_ext_subset_left)
      bSet.B_ext_subset_right)

theorem namedIntegral_grid_bounds (f : NamedUnitTrainingScore Γ X σ) {μ : bSet B → bSet B}
    (law : NamedFiniteCutLaw Γ X σ μ) (one : Γ ≤ μ X =ᴮ checkedCut 1) (m : ℕ) (hm : 0 < m) :
    Γ ≤ (namedScoreGridSum f μ m (fun j => cutMeshValue m j.val) ⊆ᴮ f.namedIntegral μ) ⊓
      (f.namedIntegral μ ⊆ᴮ namedScoreGridSum f μ m (fun j => cutMeshValue m (j.val+1))) := by
  refine le_inf ?_ (countableCutSup_le_of_forall (fun n => (f.strictLayerSum_grid_bounds law one m hm n).trans inf_le_right))
  apply namedCutSlackLE_of_arbitrarily_small
  · exact finiteWeightedCut_typed _ _ (fun j => (le_inf le_rfl (f.meshCell_measurable law.sigma m j.val)).trans (law.typed _))
  · exact (f.namedIntegral_unit law).1
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  have hIn : Γ ≤ f.strictLayerSum μ n ⊆ᴮ f.namedIntegral μ :=
    le_countableCutSup_of_le_one n (f.strictLayerSum_unit law n).1 bSet.subset_self
  have hLe := bSet.subset_trans' ((f.strictLayerSum_grid_bounds law one m hm n).trans inf_le_left)
    (addCut_subset_mono hIn bSet.subset_self)
  have hn' : (1 / (n+1 : ℕ) : ℚ) ≤ ε := by simpa only [Nat.cast_add,Nat.cast_one] using hn.le
  exact namedCutSlackLE_mono (f.namedIntegral_unit law).1 hn'
    (namedCutSlackLE_of_subset_add_checked (f.namedIntegral_unit law).1 hLe)

end NamedUnitTrainingScore

#print axioms NamedUnitTrainingScore.namedIntegral_grid_bounds

end A4CH
