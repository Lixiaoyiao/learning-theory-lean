import A4CHNamedIntegralGrid
import A4CHNamedScoreGridComparison
import A4CHNamedCutComplement

/-! A section and its complement have internal integrals summing to one. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {Γ : B} {X σ : bSet B} {μ : bSet B → bSet B}

theorem namedPartition_weightOne (law : NamedFiniteCutLaw Γ X σ μ) (one : Γ ≤ μ X =ᴮ checkedCut 1)
    {I : Type} [Fintype I] (P : I → bSet B)
    (hP : ∀ i, Γ ≤ P i ∈ᴮ σ) (hX : ∀ i z, Γ ⊓ (z ∈ᴮ P i) ≤ z ∈ᴮ X)
    (hCover : ∀ z, Γ ⊓ (z ∈ᴮ X) ≤ ⨆ i, z ∈ᴮ P i)
    (hDisj : ∀ i j, i ≠ j → Γ ≤ namedDisjointValue (P i) (P j)) :
    Γ ≤ finiteWeightedCut (fun _ : I => 1) (fun i => μ (P i)) =ᴮ checkedCut 1 := by
  have hx := namedPartition_event_eq_mask (U := X) P (fun _ => true) bSet.subset_self hCover
    (fun p z => by simpa only [if_true] using hX p z)
  have hMass := bSet.bv_trans ((le_inf le_rfl hx).trans (law.congr _ _))
    (namedFiniteCutLaw_union_mask law P (fun _ => true) hP hDisj)
  exact bSet.bv_trans (bSet.bv_symm (by simpa using hMass)) one

namespace NamedUnitTrainingScore

theorem meshUpper_eq_lower_add (f : NamedUnitTrainingScore Γ X σ)
    (law : NamedFiniteCutLaw Γ X σ μ) (one : Γ ≤ μ X =ᴮ checkedCut 1) (m : ℕ) (hm : 0 < m) :
    Γ ≤ namedScoreGridSum f μ m (fun j => cutMeshValue m (j.val+1)) =ᴮ
      addCut (namedScoreGridSum f μ m (fun j => cutMeshValue m j.val)) (checkedCut (1/(m : ℚ))) := by
  let P (j : Fin (m+1)) := f.meshCell m j.val
  let M (j : Fin (m+1)) := μ (P j)
  let w (j : Fin (m+1)) := cutMeshValue m j.val
  let δ : ℚ := 1/m
  have hw (j) : 0 ≤ w j := by unfold w cutMeshValue; positivity
  have hδ : 0 ≤ δ := by positivity
  have hP (j : Fin (m+1)) := f.meshCell_measurable law.sigma m j.val
  have hM (j) : Γ ≤ M j ∈ᴮ roundedCutCarrier B := (le_inf le_rfl (hP j)).trans (law.typed _)
  have h1 := namedPartition_weightOne law one P hP
    (fun i z => bSet.mem_of_mem_subset (le_top.trans (f.meshCell_subset m i.val))
      (inf_le_right : Γ ⊓ (z ∈ᴮ P i) ≤ z ∈ᴮ P i))
    (f.meshCell_cover m hm) (fun i j hij => f.meshCell_disjoint m hm (fun h => hij (Fin.ext h)))
  have hδeq := bSet.bv_trans (finiteWeightedCut_uniform δ M hδ hM)
    (bSet.bv_trans (scaleCut_congr δ h1)
      (le_top.trans ((scaleCut_checked δ 1 hδ).trans_eq (by rw [mul_one]))))
  have hW : (fun j : Fin (m+1) => cutMeshValue m (j.val+1)) = (fun j => w j + δ) := by
    funext j
    simp [cutMeshValue,w,δ,Nat.cast_add,add_div]
  unfold namedScoreGridSum
  rw [hW]
  exact bSet.bv_trans (finiteWeightedCut_add_coefficients w (fun _ => δ) M hw (fun _ => hδ) hM)
    (addCut_congr bSet.bv_refl hδeq)

set_option maxHeartbeats 1800000 in
/-- Two pointwise complementary scores enclose one by the two sums of
their lower and upper grids. -/
theorem pair_mesh_brackets_one (f g : NamedUnitTrainingScore Γ X σ)
    (law : NamedFiniteCutLaw Γ X σ μ) (one : Γ ≤ μ X =ᴮ checkedCut 1)
    (hSum : ∀ s, Γ ⊓ (s ∈ᴮ X) ≤ addCut (f.value s) (g.value s) =ᴮ checkedCut 1)
    (m : ℕ) (hm : 0 < m) :
    let L (u : NamedUnitTrainingScore Γ X σ) := namedScoreGridSum u μ m (fun j => cutMeshValue m j.val)
    let U (u : NamedUnitTrainingScore Γ X σ) := namedScoreGridSum u μ m (fun j => cutMeshValue m (j.val+1))
    Γ ≤ (addCut (L f) (L g) ⊆ᴮ checkedCut 1) ⊓ (checkedCut 1 ⊆ᴮ addCut (U f) (U g)) := by
  let F : Bool → NamedUnitTrainingScore Γ X σ := fun i => if i then g else f
  let K := Bool → Fin (m+1)
  letI : Fintype K := @Pi.instFintype Bool (fun _ => Fin (m+1)) bSet.decidable_eq_𝔹 inferInstance inferInstance
  let P := commonScoreCell F m
  let M (p : K) := μ (P p)
  let lo (j : Fin (m+1)) := cutMeshValue m j.val
  let up (j : Fin (m+1)) := cutMeshValue m (j.val+1)
  have hLo (j) : 0 ≤ lo j := by unfold lo cutMeshValue; positivity
  have hUp (j) : 0 ≤ up j := by unfold up cutMeshValue; positivity
  have hP (p : K) := commonScoreCell_measurable F law.sigma m p
  have hM (p : K) : Γ ≤ M p ∈ᴮ roundedCutCarrier B := (le_inf le_rfl (hP p)).trans (law.typed _)
  have hOne := namedPartition_weightOne law one P hP
    (fun i z => (inf_le_right.trans_eq (commonScoreCell_mem F m i z)).trans inf_le_left)
    (commonScoreCell_cover F m hm) (fun _ _ h => commonScoreCell_disjoint F m hm h)
  have hp (w : Fin (m+1) → ℚ) (hW : ∀ j, 0 ≤ w j) :
      Γ ≤ addCut (namedScoreGridSum f μ m w) (namedScoreGridSum g μ m w) =ᴮ
        finiteWeightedCut (fun p : K => w (p false) + w (p true)) M := by
    have eF : Γ ≤ namedScoreGridSum f μ m w =ᴮ finiteWeightedCut (fun p : K => w (p false)) M :=
      namedScoreGridSum_common F law m hm false w hW
    have eG : Γ ≤ namedScoreGridSum g μ m w =ᴮ finiteWeightedCut (fun p : K => w (p true)) M :=
      namedScoreGridSum_common F law m hm true w hW
    exact bSet.bv_trans (addCut_congr eF eG)
      (bSet.bv_symm (finiteWeightedCut_add_coefficients _ _ M (fun p => hW (p false)) (fun p => hW (p true)) hM))
  have hAt (p : K) (s : bSet B) :
      Γ ⊓ (s ∈ᴮ P p) ≤ (checkedCut (lo (p false) + lo (p true)) ⊆ᴮ checkedCut 1) ⊓
        (checkedCut 1 ⊆ᴮ checkedCut (up (p false) + up (p true))) := by
    let D := Γ ⊓ (s ∈ᴮ P p)
    have hMem := inf_le_right.trans_eq (commonScoreCell_mem F m p s) (a := D)
    have hD : D ≤ Γ ⊓ (s ∈ᴮ X) := le_inf inf_le_left (hMem.trans inf_le_left)
    have hCell (i : Bool) := (F i).meshCell_at m (p i).val s (show D ≤ Γ from inf_le_left)
      (hMem.trans (inf_le_right.trans (iInf_le _ i)))
    have hSmall (i : Bool) : D ≤ checkedCut (lo (p i)) ⊆ᴮ (F i).value s := (hCell i).trans inf_le_left
    have hLarge (i : Bool) : D ≤ (F i).value s ⊆ᴮ checkedCut (up (p i)) :=
      (le_inf hD ((hCell i).trans inf_le_right)).trans (cut_upper_on_not_lower ((F i).typed s) (up (p i)))
    have hLo' := addCut_subset_mono (hSmall false) (hSmall true)
    have hUp' := addCut_subset_mono (hLarge false) (hLarge true)
    have hS := hD.trans (hSum s)
    have eL := le_top.trans (addCut_checked (B := B) (lo (p false)) (lo (p true))) (a := D)
    have eU := le_top.trans (addCut_checked (B := B) (up (p false)) (up (p true))) (a := D)
    exact le_inf (bSet.bv_rw'' hS (bSet.bv_rw'' eL hLo' bSet.B_ext_subset_left) bSet.B_ext_subset_right)
      (bSet.bv_rw'' eU (bSet.bv_rw'' hS hUp' bSet.B_ext_subset_left) bSet.B_ext_subset_right)
  have h1 := namedWeightedPartition_compare law P (fun p => lo (p false) + lo (p true)) (fun _ => 1)
    hP (fun p => add_nonneg (hLo _) (hLo _)) (fun _ => zero_le_one) (fun p s => (hAt p s).trans inf_le_left)
  have h2 := namedWeightedPartition_compare law P (fun _ => 1) (fun p => up (p false) + up (p true))
    hP (fun _ => zero_le_one) (fun p => add_nonneg (hUp _) (hUp _)) (fun p s => (hAt p s).trans inf_le_right)
  exact le_inf (bSet.bv_rw'' hOne (bSet.bv_rw'' (bSet.bv_symm (hp lo hLo)) h1 bSet.B_ext_subset_left)
      bSet.B_ext_subset_right)
    (bSet.bv_rw'' (bSet.bv_symm (hp up hUp)) (bSet.bv_rw'' hOne h2 bSet.B_ext_subset_left)
      bSet.B_ext_subset_right)

set_option maxHeartbeats 1800000 in
theorem namedIntegral_add_eq_one_of_pointwise (f g : NamedUnitTrainingScore Γ X σ)
    (law : NamedFiniteCutLaw Γ X σ μ) (one : Γ ≤ μ X =ᴮ checkedCut 1)
    (hSum : ∀ s, Γ ⊓ (s ∈ᴮ X) ≤ addCut (f.value s) (g.value s) =ᴮ checkedCut 1) :
    Γ ≤ addCut (f.namedIntegral μ) (g.namedIntegral μ) =ᴮ checkedCut 1 := by
  let A := addCut (f.namedIntegral μ) (g.namedIntegral μ)
  have hT : Γ ≤ A ∈ᴮ roundedCutCarrier B :=
    addCut_typed (f.namedIntegral_unit law).1 (g.namedIntegral_unit law).1
  have hOne := le_top.trans (checkedCut_typed (B := B) 1) (a := Γ)
  have hApprox (m : ℕ) (hm : 0 < m) :
      Γ ≤ (A ⊆ᴮ addCut (checkedCut 1) (checkedCut (2/(m : ℚ)))) ⊓
        (checkedCut 1 ⊆ᴮ addCut A (checkedCut (2/(m : ℚ)))) := by
    let L (u : NamedUnitTrainingScore Γ X σ) := namedScoreGridSum u μ m (fun j => cutMeshValue m j.val)
    let U (u : NamedUnitTrainingScore Γ X σ) := namedScoreGridSum u μ m (fun j => cutMeshValue m (j.val+1))
    let d : ℚ := 1/(m : ℚ)
    let D := checkedCut (B := B) d
    have h := pair_mesh_brackets_one f g law one hSum m hm
    have e (u : NamedUnitTrainingScore Γ X σ) : Γ ≤ U u =ᴮ addCut (L u) D :=
      meshUpper_eq_lower_add u law one m hm
    have hUp : Γ ≤ addCut (U f) (U g) =ᴮ addCut (addCut (L f) (L g)) (checkedCut (2/(m : ℚ))) := by
      have hReorder : Γ ≤ addCut (addCut (L f) D) (addCut (L g) D) =ᴮ
          addCut (addCut (L f) (L g)) (addCut D D) := by
        exact bSet.bv_trans (le_top.trans (addCut_assoc _ _ _))
          (bSet.bv_trans (addCut_congr bSet.bv_refl
            (bSet.bv_trans (bSet.bv_symm (le_top.trans (addCut_assoc _ _ _)))
              (bSet.bv_trans (addCut_congr (le_top.trans (addCut_comm _ _)) bSet.bv_refl)
                (le_top.trans (addCut_assoc _ _ _)))))
            (bSet.bv_symm (le_top.trans (addCut_assoc _ _ _))))
      have hChecked := (addCut_checked (B := B) d d).trans_eq (by
        have he : d+d = 2/(m : ℚ) := by unfold d; ring
        rw [he])
      exact bSet.bv_trans (addCut_congr (e f) (e g))
        (bSet.bv_trans hReorder (addCut_congr bSet.bv_refl (le_top.trans hChecked)))
    have hf := namedIntegral_grid_bounds f law one m hm
    have hg := namedIntegral_grid_bounds g law one m hm
    exact le_inf (bSet.subset_trans' (addCut_subset_mono (hf.trans inf_le_right) (hg.trans inf_le_right))
        (bSet.bv_rw'' (ϕ := fun C => C ⊆ᴮ addCut (checkedCut 1) (checkedCut (2/(m : ℚ))))
          (bSet.bv_symm hUp) (addCut_subset_mono (h.trans inf_le_left) bSet.subset_self) bSet.B_ext_subset_left))
      (bSet.subset_trans' (bSet.bv_rw'' hUp (h.trans inf_le_right) bSet.B_ext_subset_right)
        (addCut_subset_mono (addCut_subset_mono (hf.trans inf_le_left) (hg.trans inf_le_left)) bSet.subset_self))
  have hw (ε : ℚ) (he : 0 < ε) : ∃ m : ℕ, 0 < m ∧ 2/(m : ℚ) ≤ ε := by
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show (0 : ℚ) < ε/2 by positivity)
    refine ⟨n+1,Nat.succ_pos _,?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    linarith [show 2/((n : ℚ)+1) = 2*(1/((n : ℚ)+1)) by ring]
  apply bSet.subset_ext
  · apply namedCutSlackLE_of_arbitrarily_small hT hOne
    intro ε he
    obtain ⟨m,hm,hε⟩ := hw ε he
    exact namedCutSlackLE_mono hOne hε (namedCutSlackLE_of_subset_add_checked hOne ((hApprox m hm).trans inf_le_left))
  · apply namedCutSlackLE_of_arbitrarily_small hOne hT
    intro ε he
    obtain ⟨m,hm,hε⟩ := hw ε he
    exact namedCutSlackLE_mono hT hε (namedCutSlackLE_of_subset_add_checked hT ((hApprox m hm).trans inf_le_right))

end NamedUnitTrainingScore

#print axioms NamedUnitTrainingScore.namedIntegral_add_eq_one_of_pointwise

end A4CH
