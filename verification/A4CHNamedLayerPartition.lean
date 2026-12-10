import A4CHNamedStrictLayerIntegral
import A4CHFiniteCutOrder
import Mathlib.Order.Interval.Finset.Fin

/-! Exact finite linear reading of layer sums on a common partition
into actual named measurable events. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 900000 in
/-- Every event resolved by a named partition is exactly the union of
the pieces on which its membership bit is true. -/
theorem namedPartition_event_eq_mask {Γ : B} {X U : bSet B} {I : Type}
    (P : I → bSet B) (b : I → Bool)
    (hU : Γ ≤ U ⊆ᴮ X) (hCover : ∀ z, Γ ⊓ (z ∈ᴮ X) ≤ ⨆ i, z ∈ᴮ P i)
    (hDecide : ∀ i z, Γ ⊓ (z ∈ᴮ P i) ≤ if b i then (z ∈ᴮ U) else (z ∈ᴮ U)ᶜ) :
    Γ ≤ U =ᴮ namedIndexedUnion (fun i => if b i then P i else ∅) := by
  apply bSet.subset_ext
  · apply namedEvent_subset_of_mem
    intro z
    let D := Γ ⊓ (z ∈ᴮ U)
    have hx : D ≤ z ∈ᴮ X := bSet.mem_of_mem_subset (inf_le_left.trans hU) inf_le_right
    rw [namedIndexedUnion_mem]
    refine (le_inf le_rfl ((le_inf inf_le_left hx).trans (hCover z))).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    by_cases hi : b i = true
    · exact le_iSup_of_le i (by rw [if_pos hi]; exact inf_le_right)
    · have hNot : D ⊓ (z ∈ᴮ P i) ≤ (z ∈ᴮ U)ᶜ :=
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (by simpa [hi] using hDecide i z)
      exact ((le_inf (inf_le_left.trans inf_le_right) hNot).trans inf_compl_eq_bot.le).trans bot_le
  · apply namedEvent_subset_of_mem
    intro z
    rw [namedIndexedUnion_mem,inf_iSup_eq']
    apply iSup_le
    intro i
    by_cases hi : b i = true
    · simpa only [hi,if_true] using hDecide i z
    · rw [if_neg hi]
      exact (bSet.bot_of_mem_empty inf_le_right).trans bot_le

namespace NamedUnitTrainingScore

variable {Γ : B} {X σ : bSet B}

theorem strictLayerSum_eq_on_partition (f : NamedUnitTrainingScore Γ X σ)
    {μ : bSet B → bSet B} (law : NamedFiniteCutLaw Γ X σ μ)
    {I : Type} [Fintype I] (P : I → bSet B) (m : ℕ)
    (b : Fin (m+1) → I → Bool)
    (hP : ∀ i, Γ ≤ P i ∈ᴮ σ)
    (hCover : ∀ z, Γ ⊓ (z ∈ᴮ X) ≤ ⨆ i, z ∈ᴮ P i)
    (hDisj : ∀ i j, i ≠ j → Γ ≤ namedDisjointValue (P i) (P j))
    (hDecide : ∀ j i z, Γ ⊓ (z ∈ᴮ P i) ≤
      if b j i then (z ∈ᴮ f.strictSuperlevel (cutMeshValue (m+1) (j.val+1)))
      else (z ∈ᴮ f.strictSuperlevel (cutMeshValue (m+1) (j.val+1)))ᶜ) :
    Γ ≤ f.strictLayerSum μ m =ᴮ
      finiteWeightedCut (fun i => ∑ j, if b j i then (1 / (m+1 : ℕ) : ℚ) else 0) (fun i => μ (P i)) := by
  let d := m+1
  let a : ℚ := 1 / d
  let L (j : Fin d) := f.strictSuperlevel (cutMeshValue d (j.val+1))
  let w (j : Fin d) (i : I) : ℚ := if b j i then 1 else 0
  have hA : 0 ≤ a := by unfold a; positivity
  have hw (j : Fin d) (i : I) : 0 ≤ w j i := by unfold w; split <;> norm_num
  have hM (i : I) := (le_inf le_rfl (hP i)).trans (law.typed _)
  have hL (j : Fin d) : Γ ≤ μ (L j) ∈ᴮ roundedCutCarrier B :=
    (le_inf le_rfl (f.strictSuperlevel_measurable _ law.sigma)).trans (law.typed _)
  have hV (j : Fin d) : Γ ≤ μ (L j) =ᴮ finiteWeightedCut (w j) (fun i => μ (P i)) := by
    have hE := namedPartition_event_eq_mask P (b j) (le_top.trans (f.strictSuperlevel_subset _))
      hCover (hDecide j)
    exact bSet.bv_trans ((le_inf le_rfl hE).trans (law.congr _ _))
      (namedFiniteCutLaw_union_mask law P (b j) hP hDisj)
  have hW : (fun i : I => ∑ j : Fin d, a * w j i) =
      (fun i : I => ∑ j : Fin d, if b j i then a else 0) := by
    funext i
    apply Finset.sum_congr rfl
    intro j _
    unfold w
    split <;> simp
  exact bSet.bv_trans (bSet.bv_symm (finiteWeightedCut_fin_const_weight d a (fun j => μ (L j)) hA hL))
    (bSet.bv_trans (finiteWeightedCut_congr (fun _ : Fin d => a) _ _ hV)
      ((finiteWeightedCut_compose (fun _ : Fin d => a) w (fun i => μ (P i)) (fun _ => hA) hw hM).trans_eq
        (by rw [hW])))

end NamedUnitTrainingScore

set_option maxHeartbeats 1100000 in
/-- Any realizable set of strict mesh bits is an initial segment.
Its length and the next mesh value give non-strict cut bounds. -/
theorem namedStrictMask_brackets {D : B} {C : bSet B} {d : ℕ} (hd : 0 < d)
    (ht : D ≤ C ∈ᴮ roundedCutCarrier B) (h₀ : D ≤ checkedCut 0 ⊆ᴮ C)
    (h₁ : D ≤ C ⊆ᴮ checkedCut 1) (mask : Fin d → Bool)
    (hAt : ∀ j : Fin d, D ≤ if mask j then (rationalTag (cutMeshValue d (j.val+1)) ∈ᴮ C)
      else (rationalTag (cutMeshValue d (j.val+1)) ∈ᴮ C)ᶜ) :
    let a : ℚ := ∑ j : Fin d, if mask j then (1 / (d : ℚ)) else 0
    D ≤ (checkedCut a ⊆ᴮ C) ⊓ (C ⊆ᴮ checkedCut (a + 1/(d : ℚ))) := by
  by_cases hBot : D = ⊥
  · rw [hBot]
    exact bot_le
  have hdQ : 0 < (d : ℚ) := by exact_mod_cast hd
  have hi (j k : Fin d) (hjk : j < k) (hk : mask k = true) : mask j = true := by
    by_contra h
    have hlt : cutMeshValue d (j.val+1) < cutMeshValue d (k.val+1) := by
      unfold cutMeshValue
      apply (div_lt_div_iff_of_pos_right hdQ).2
      exact_mod_cast (Nat.succ_lt_succ hjk)
    have hu := (le_inf le_rfl (by simpa only [hk,if_true] using hAt k)).trans (cut_down ht hlt)
    have hv := (show D ≤ (rationalTag (cutMeshValue d (j.val+1)) ∈ᴮ C)ᶜ by
      simpa only [h,if_false] using hAt j)
    exact hBot (bot_unique ((le_inf hu hv).trans inf_compl_eq_bot.le))
  have hPrefix : ∃ k : ℕ, k ≤ d ∧ ∀ j : Fin d, mask j = true ↔ j.val < k := by
    let T := Finset.univ.filter (fun j => mask j = false)
    by_cases hT : T.Nonempty
    · let k := T.min' hT
      have hTk : k ∈ T := Finset.min'_mem T hT
      have hMaskk : mask k = false := (Finset.mem_filter.mp hTk).2
      refine ⟨k.val,k.isLt.le,fun j => ⟨?_,?_⟩⟩
      · intro h
        by_contra hNot
        rcases eq_or_lt_of_le (le_of_not_gt hNot) with hEq | hGt
        · exact Bool.noConfusion (h.symm.trans ((Fin.ext hEq.symm) ▸ hMaskk))
        · exact Bool.noConfusion ((hi k j hGt h).symm.trans hMaskk)
      · intro hj
        by_contra h
        have hJ : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using h⟩
        exact not_le_of_gt hj (Finset.min'_le T j hJ)
    · refine ⟨d,le_rfl,fun j => ⟨fun _ => j.isLt,fun _ => ?_⟩⟩
      by_contra h
      exact hT ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using h⟩⟩
  obtain ⟨k,hkd,hmask⟩ := hPrefix
  have hCount : (Finset.univ.filter (fun j : Fin d => mask j = true)).card = k := by
    rcases hkd.eq_or_lt with hk | hk
    · subst k
      simp [fun j : Fin d => (hmask j).2 j.isLt]
    · let t : Fin d := ⟨k,hk⟩
      have hEq : (Finset.univ.filter (fun j : Fin d => mask j = true)) = Finset.Iio t := by
        ext j
        simp [hmask,show j < t ↔ j.val < k from Iff.rfl]
      rw [hEq,Fin.card_Iio]
  have hCoeff : (∑ j : Fin d, if mask j then (1 / (d : ℚ)) else 0) = cutMeshValue d k := by
    rw [← Finset.sum_filter,Finset.sum_const,hCount]
    unfold cutMeshValue
    simp [div_eq_mul_inv]
  dsimp only
  rw [hCoeff]
  apply le_inf
  · by_cases hk : k = 0
    · simpa only [hk,cutMeshValue,Nat.cast_zero,zero_div] using h₀
    · let j : Fin d := ⟨k-1,by omega⟩
      have hj : j.val + 1 = k := by dsimp [j]; omega
      have hBit : D ≤ rationalTag (cutMeshValue d k) ∈ᴮ C := by
        simpa only [(hmask j).2 (by dsimp [j]; omega),if_true,hj] using hAt j
      rw [checkedCut_subset_name]
      exact le_iInf fun r => (le_inf le_rfl hBit).trans (cut_down ht r.property)
  · by_cases hk : k = d
    · apply bSet.subset_trans' h₁
      apply le_top.trans
      apply namedCheckedCut_mono
      have hEq : cutMeshValue d k = 1 := by rw [hk]; simp [cutMeshValue,ne_of_gt hdQ]
      rw [hEq]
      exact le_add_of_nonneg_right (by positivity)
    · let j : Fin d := ⟨k,lt_of_le_of_ne hkd hk⟩
      have hm : mask j ≠ true := fun h => (lt_irrefl k) ((hmask j).1 h)
      have hv : D ≤ (rationalTag (cutMeshValue d (k+1)) ∈ᴮ C)ᶜ := by
        simpa only [hm,if_false] using hAt j
      have he : cutMeshValue d (k+1) = cutMeshValue d k + 1 / (d : ℚ) := by
        simp [cutMeshValue,Nat.cast_add,add_div]
      rw [← he]
      apply cutSubset_of_checked (roundedCut_subset ht)
      intro r
      rw [checkedCut_mem]
      by_cases hr : r < cutMeshValue d (k+1)
      · rw [if_pos hr]; exact le_top
      · rw [if_neg hr]
        have hBit : D ⊓ (rationalTag r ∈ᴮ C) ≤ rationalTag (cutMeshValue d (k+1)) ∈ᴮ C := by
          rcases eq_or_lt_of_le (le_of_not_gt hr) with h | h
          · rw [h]; exact inf_le_right
          · exact cut_down ht h
        exact (le_inf hBit (inf_le_left.trans hv)).trans inf_compl_eq_bot.le

#print axioms NamedUnitTrainingScore.strictLayerSum_eq_on_partition
#print axioms namedStrictMask_brackets

end A4CH
