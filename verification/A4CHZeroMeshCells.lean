import A4CHMixedScoreGrid
import A4CHNamedScoreNull

/-! A named nonnegative section probability whose lower meshes all
vanish must vanish outside one actual countable null training event. -/

open A4Borel A4BooleanReal A4CodedNull Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem nonnegativeTailFold {Γ : B} (w : ℕ → ℚ) (A : ℕ → bSet B) (n : ℕ)
    (h0 : ∀ j < n, Γ ≤ checkedCut 0 ⊆ᴮ A j)
    (hw : ∀ j < n, 0 ≤ w j) :
    Γ ≤ checkedCut 0 ⊆ᴮ weightedCutTailFold w A n := by
  induction n with
  | zero => exact bSet.subset_self
  | succ n ih =>
    have h := scaleCut_subset_mono (w n) (h0 n (by omega))
    have he : Γ ≤ scaleCut (w n) (checkedCut 0) =ᴮ checkedCut 0 :=
      le_top.trans (by simpa only [mul_zero] using scaleCut_checked (B := B) (w n) 0 (hw n (by omega)))
    have hs := bSet.bv_rw'' he h bSet.B_ext_subset_left
    have ht := addCut_subset_mono (ih (fun j hj => h0 j (by omega)) (fun j hj => hw j (by omega))) hs
    have h00 : Γ ≤ addCut (checkedCut 0) (checkedCut 0) =ᴮ checkedCut 0 := by
      simpa only [add_zero] using le_top.trans (addCut_checked (B := B) 0 0)
    exact bSet.bv_rw'' h00 ht bSet.B_ext_subset_left

private theorem scaleCut_le_tailFold {Γ : B} (w : ℕ → ℚ) (A : ℕ → bSet B) (n : ℕ)
    (hA : ∀ j < n, Γ ≤ A j ∈ᴮ roundedCutCarrier B)
    (h0 : ∀ j < n, Γ ≤ checkedCut 0 ⊆ᴮ A j)
    (hw : ∀ j < n, 0 ≤ w j) (j : ℕ) (hj : j < n) :
    Γ ≤ scaleCut (w j) (A j) ⊆ᴮ weightedCutTailFold w A n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hp := weightedCutTailFold_typed w A n (fun k hk => hA k (by omega))
    have ha := scaleCut_typed (w n) (hA n (by omega))
    by_cases h : j = n
    · subst j
      have hh := le_addCut_of_nonnegative ha (nonnegativeTailFold w A n (fun k hk => h0 k (by omega)) (fun k hk => hw k (by omega)))
      exact bSet.bv_rw'' (le_top.trans (addCut_comm _ _)) hh bSet.B_ext_subset_right
    · have hh := ih (fun k hk => hA k (by omega)) (fun k hk => h0 k (by omega)) (fun k hk => hw k (by omega)) (by omega)
      have hs := scaleCut_subset_mono (w n) (h0 n (by omega))
      have he : Γ ≤ scaleCut (w n) (checkedCut 0) =ᴮ checkedCut 0 :=
        le_top.trans (by simpa only [mul_zero] using scaleCut_checked (B := B) (w n) 0 (hw n (by omega)))
      exact bSet.subset_trans' hh (le_addCut_of_nonnegative hp (bSet.bv_rw'' he hs bSet.B_ext_subset_left))

private theorem scaleCut_nonpositive_reflects {Γ : B} {C : bSet B} {w : ℚ}
    (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B) (hw : 0 < w)
    (h0 : Γ ≤ scaleCut w C ⊆ᴮ checkedCut 0) :
    Γ ≤ C ⊆ᴮ checkedCut 0 := by
  apply cutSubset_of_checked (roundedCut_subset hC)
  intro q
  by_cases hq : q < 0
  · rw [checkedCut_mem,if_pos hq]
    exact le_top
  · rw [checkedCut_mem,if_neg hq]
    let D := Γ ⊓ (rationalTag q ∈ᴮ C)
    have h : D ≤ rationalTag (q*w) ∈ᴮ scaleCut w C := by
      rw [scaleCut_mem hw,mul_div_cancel_right₀ _ hw.ne']
      exact inf_le_right
    have h' := bSet.mem_of_mem_subset (inf_le_left.trans h0) h
    rwa [checkedCut_mem,if_neg (not_lt.mpr (mul_nonneg (le_of_not_gt hq) hw.le))] at h'

/-- A cell with strictly positive weight in a null lower mesh has zero
training mass. -/
theorem namedPositiveMeshCell_null {Γ : B} {S σ : bSet B}
    (f : NamedUnitTrainingScore Γ S σ) {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ S σ μ) (m j : ℕ) (hm : 0 < m) (hj : 0 < j) (hj' : j ≤ m)
    (hTotal : Γ ≤ namedScoreGridSum f μ m (fun i => cutMeshValue m i.val) ⊆ᴮ checkedCut 0) :
    Γ ≤ μ (f.meshCell m j) =ᴮ checkedCut 0 := by
  let A (j : ℕ) := μ (f.meshCell m j)
  let w (j : ℕ) := cutMeshValue m j
  have hA (k : ℕ) : Γ ≤ A k ∈ᴮ roundedCutCarrier B :=
    (le_inf le_rfl (f.meshCell_measurable hμ.sigma m k)).trans (hμ.typed _)
  have h0 (k : ℕ) : Γ ≤ checkedCut 0 ⊆ᴮ A k :=
    (le_inf le_rfl (f.meshCell_measurable hμ.sigma m k)).trans (hμ.nonnegative _)
  have hw (k : ℕ) : 0 ≤ w k := by unfold w cutMeshValue; positivity
  have hwj : 0 < w j := by unfold w cutMeshValue; positivity
  have hP := scaleCut_le_tailFold w A (m+1) (fun k _ => hA k) (fun k _ => h0 k) (fun k _ => hw k) j (by omega)
  have he := finiteWeightedCut_fin_tailFold w A (m+1) (fun k _ => hA k)
  have hs : Γ ≤ scaleCut (w j) (A j) ⊆ᴮ checkedCut 0 := bSet.subset_trans'
    (bSet.bv_rw'' (bSet.bv_symm he) hP bSet.B_ext_subset_right) hTotal
  exact bSet.subset_ext (scaleCut_nonpositive_reflects (hA j) hwj hs) (h0 j)

#print axioms namedPositiveMeshCell_null

end A4CH
