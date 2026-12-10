import A4CHNamedScoreSup
import A4CHNamedHahnScale

/-! Strict rational level events of named scores and the corresponding
monotone convergence identity for simple lower sums. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem countableCutSup_const (C : bSet B) (hC : (⊤ : B) ≤ C ⊆ᴮ modelRationalNameCarrier B) :
    (⊤ : B) ≤ countableCutSup (fun _ => C) =ᴮ C := by
  apply namedCut_eq_of_checked_mem (C := countableCutSup (fun _ => C)) (D := C) (cutName_subset _) hC
  intro q
  rw [countableCutSup_mem,iSup_const]

set_option maxHeartbeats 900000 in
/-- Addition commutes with a common increasing index for actual cut names. -/
theorem addCut_countableCutSup_of_monotone {Γ : B} (C D : ℕ → bSet B)
    (hC : ∀ i j : ℕ, i ≤ j → Γ ≤ C i ⊆ᴮ C j)
    (hD : ∀ i j : ℕ, i ≤ j → Γ ≤ D i ⊆ᴮ D j) :
    Γ ≤ addCut (countableCutSup C) (countableCutSup D) =ᴮ
      countableCutSup (fun n => addCut (C n) (D n)) := by
  apply namedCut_eq_of_checked_mem (C := addCut (countableCutSup C) (countableCutSup D))
    (D := countableCutSup (fun n => addCut (C n) (D n)))
    (le_top.trans (cutName_subset _)) (le_top.trans (cutName_subset _))
  intro q
  rw [addCut_mem,countableCutSup_mem]
  simp only [addCut_mem,countableCutSup_mem,inf_iSup_eq',iSup_inf_eq']
  apply le_antisymm
  · apply iSup_le
    intro xy
    apply iSup_le
    intro j
    apply iSup_le
    intro i
    let k := max i j
    refine le_iSup_of_le k (le_iSup_of_le xy (le_inf inf_le_left (le_inf ?_ ?_)))
    · exact bSet.mem_of_mem_subset (inf_le_left.trans (hC i k (le_max_left _ _)))
        (inf_le_right.trans inf_le_left)
    · exact bSet.mem_of_mem_subset (inf_le_left.trans (hD j k (le_max_right _ _)))
        (inf_le_right.trans inf_le_right)
  · apply iSup_le
    intro n
    apply iSup_le
    intro xy
    exact le_iSup_of_le xy (le_iSup_of_le n (le_iSup_of_le n le_rfl))

theorem finiteCutSum_countableCutSup_of_monotone {Γ : B} (m : ℕ) (C : ℕ → Fin m → bSet B)
    (h : ∀ i j : ℕ, i ≤ j → ∀ k, Γ ≤ C i k ⊆ᴮ C j k) :
    Γ ≤ finiteCutSum m (fun k => countableCutSup (fun n => C n k)) =ᴮ
      countableCutSup (fun n => finiteCutSum m (C n)) := by
  induction m with
  | zero =>
    change Γ ≤ checkedCut 0 =ᴮ countableCutSup (fun _ => checkedCut 0)
    exact bSet.bv_symm (le_top.trans (countableCutSup_const _ (cutName_subset _)))
  | succ m ih =>
    let first := fun n => C n 0
    let rest := fun n => finiteCutSum m (C n ∘ Fin.succ)
    change Γ ≤ addCut (countableCutSup first)
      (finiteCutSum m (fun k => countableCutSup (fun n => C n k.succ))) =ᴮ
        countableCutSup (fun n => addCut (first n) (rest n))
    have ih' := ih (fun n k => C n k.succ) (fun i j hij k => h i j hij k.succ)
    exact bSet.bv_trans (addCut_congr bSet.bv_refl ih')
      (addCut_countableCutSup_of_monotone first rest (fun i j hij => h i j hij 0)
        (fun i j hij => finiteCutSum_mono _ _ _ (fun k => h i j hij k.succ)))

namespace NamedUnitTrainingScore

variable {Γ : B} {X σ : bSet B}

def strictSuperlevel (f : NamedUnitTrainingScore Γ X σ) (q : ℚ) : bSet B :=
  namedIndexedUnion (fun p : {p : ℚ // q < p} => namedRelativeComplement X (f.sublevel p.val))

theorem strictSuperlevel_measurable (f : NamedUnitTrainingScore Γ X σ) (q : ℚ)
    (hσ : Γ ≤ sigmaFamilyValue X σ) : Γ ≤ f.strictSuperlevel q ∈ᴮ σ :=
  namedCountableUnion_sigma _ hσ (fun p => namedRelativeComplement_sigma hσ (f.measurable p.val))

set_option maxHeartbeats 850000 in
theorem strictSuperlevel_mem (f : NamedUnitTrainingScore Γ X σ) (q : ℚ) (z : bSet B) :
    (Γ ⊓ (z ∈ᴮ X)) ⊓ (z ∈ᴮ f.strictSuperlevel q) =
      (Γ ⊓ (z ∈ᴮ X)) ⊓ (rationalTag q ∈ᴮ f.value z) := by
  let G := Γ ⊓ (z ∈ᴮ X)
  have hLocal (p : ℚ) :
      G ⊓ (z ∈ᴮ namedRelativeComplement X (f.sublevel p)) = G ⊓ (checkedCut p ⊆ᴮ f.value z) := by
    rw [namedRelativeComplement_mem,← inf_assoc,inf_right_idem]
    have restrictCompl (x : B) : G ⊓ (G ⊓ x)ᶜ = G ⊓ xᶜ := by
      rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
    have h := f.sublevelValue p z
    change G ⊓ (z ∈ᴮ f.sublevel p) = G ⊓ (checkedCut p ⊆ᴮ f.value z)ᶜ at h
    rw [← restrictCompl, h, restrictCompl, compl_compl]
  change G ⊓ (z ∈ᴮ f.strictSuperlevel q) = _
  rw [strictSuperlevel,namedIndexedUnion_mem,inf_iSup_eq']
  simp only [hLocal]
  apply le_antisymm
  · apply iSup_le
    intro p
    exact le_inf inf_le_left (bSet.mem_of_mem_subset inf_le_right
      (by rw [checkedCut_mem,if_pos p.property]; exact le_top))
  · have hRound := (f.typed z).trans_eq (roundedCutCarrier_mem (f.value z))
    have hLocalRound := deduction.mpr (hRound.trans (inf_le_right.trans (iInf_le _ q)))
    refine (le_inf inf_le_left hLocalRound).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro p
    refine le_iSup_of_le p (le_inf inf_le_left ?_)
    apply cutSubset_of_checked (C := checkedCut p.val) (le_top.trans (cutName_subset _))
    intro r
    by_cases hr : r < p.val
    · rw [checkedCut_mem,if_pos hr,inf_top_eq]
      exact cut_down (f.typed z) hr
    · rw [checkedCut_mem,if_neg hr,inf_bot_eq]
      exact bot_le

theorem strictSuperlevel_subset (f : NamedUnitTrainingScore Γ X σ) (q : ℚ) :
    (⊤ : B) ≤ f.strictSuperlevel q ⊆ᴮ X := by
  apply namedEvent_subset_of_mem
  intro z
  rw [strictSuperlevel,namedIndexedUnion_mem,inf_iSup_eq']
  apply iSup_le
  intro p
  rw [namedRelativeComplement_mem]
  exact inf_le_right.trans inf_le_left

theorem strictSuperlevel_mono (f g : NamedUnitTrainingScore Γ X σ) (q : ℚ)
    (h : ∀ z, Γ ⊓ (z ∈ᴮ X) ≤ f.value z ⊆ᴮ g.value z) :
    Γ ≤ f.strictSuperlevel q ⊆ᴮ g.strictSuperlevel q := by
  apply namedEvent_subset_of_mem
  intro z
  have hz : Γ ⊓ (z ∈ᴮ f.strictSuperlevel q) ≤ z ∈ᴮ X :=
    bSet.mem_of_mem_subset (le_top.trans (f.strictSuperlevel_subset q)) inf_le_right
  have hG := le_inf (inf_le_left : Γ ⊓ (z ∈ᴮ f.strictSuperlevel q) ≤ Γ) hz
  have hF := ((le_inf hG inf_le_right).trans_eq (f.strictSuperlevel_mem q z)).trans inf_le_right
  have hBit := bSet.mem_of_mem_subset (hG.trans (h z)) hF
  exact ((le_inf hG hBit).trans_eq (g.strictSuperlevel_mem q z).symm).trans inf_le_right

theorem strictSuperlevel_countableSup (f : ℕ → NamedUnitTrainingScore Γ X σ)
    (hσ : Γ ≤ sigmaFamilyValue X σ) (q : ℚ) :
    Γ ≤ (NamedUnitTrainingScore.countableSup f hσ).strictSuperlevel q =ᴮ
      namedIndexedUnion (fun n => (f n).strictSuperlevel q) := by
  let g := NamedUnitTrainingScore.countableSup f hσ
  let U := namedIndexedUnion (fun n => (f n).strictSuperlevel q)
  apply namedEvent_eq_of_mem
  intro z
  have hSg : Γ ⊓ (z ∈ᴮ g.strictSuperlevel q) ≤ z ∈ᴮ X :=
    bSet.mem_of_mem_subset (le_top.trans (g.strictSuperlevel_subset q)) inf_le_right
  have hSf (n : ℕ) : Γ ⊓ (z ∈ᴮ (f n).strictSuperlevel q) ≤ z ∈ᴮ X :=
    bSet.mem_of_mem_subset (le_top.trans (f n |>.strictSuperlevel_subset q)) inf_le_right
  have hGg : Γ ⊓ (z ∈ᴮ g.strictSuperlevel q) =
      (Γ ⊓ (z ∈ᴮ X)) ⊓ (z ∈ᴮ g.strictSuperlevel q) :=
    le_antisymm (le_inf (le_inf inf_le_left hSg) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
  have hGf (n : ℕ) : Γ ⊓ (z ∈ᴮ (f n).strictSuperlevel q) =
      (Γ ⊓ (z ∈ᴮ X)) ⊓ (z ∈ᴮ (f n).strictSuperlevel q) :=
    le_antisymm (le_inf (le_inf inf_le_left (hSf n)) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
  change Γ ⊓ (z ∈ᴮ g.strictSuperlevel q) = Γ ⊓ (z ∈ᴮ U)
  rw [hGg,g.strictSuperlevel_mem]
  change (Γ ⊓ (z ∈ᴮ X)) ⊓ (rationalTag q ∈ᴮ countableCutSup (fun n => (f n).value z)) =
    Γ ⊓ (z ∈ᴮ namedIndexedUnion (fun n => (f n).strictSuperlevel q))
  rw [countableCutSup_mem,namedIndexedUnion_mem,inf_iSup_eq',inf_iSup_eq']
  exact iSup_congr (fun n => ((hGf n).trans ((f n).strictSuperlevel_mem q z)).symm)

/-- A lower layer sum at mesh size `m+1`. Thresholds are strict so
that their events commute with increasing limits, including ties. -/
def strictLayerSum (f : NamedUnitTrainingScore Γ X σ) (μ : bSet B → bSet B) (m : ℕ) : bSet B :=
  scaleCut (1 / (m+1 : ℕ)) (finiteCutSum (m+1) (fun j =>
    μ (f.strictSuperlevel (cutMeshValue (m+1) (j.val+1)))))

set_option maxHeartbeats 1000000 in
theorem strictLayerSum_countableSup (f : ℕ → NamedUnitTrainingScore Γ X σ)
    {μ : bSet B → bSet B} (law : NamedCountablyAdditiveCutCharge Γ σ μ)
    (hσ : Γ ≤ sigmaFamilyValue X σ)
    (hf : ∀ i j : ℕ, i ≤ j → ∀ z, Γ ⊓ (z ∈ᴮ X) ≤ (f i).value z ⊆ᴮ (f j).value z)
    (m : ℕ) :
    Γ ≤ (NamedUnitTrainingScore.countableSup f hσ).strictLayerSum μ m =ᴮ
      countableCutSup (fun n => (f n).strictLayerSum μ m) := by
  let F (j : Fin (m+1)) (n : ℕ) := (f n).strictSuperlevel (cutMeshValue (m+1) (j.val+1))
  let h := NamedUnitTrainingScore.countableSup f hσ
  have hF (j : Fin (m+1)) (n : ℕ) : Γ ≤ F j n ∈ᴮ σ := (f n).strictSuperlevel_measurable _ hσ
  have hMono (i j : ℕ) (hij : i ≤ j) (k : Fin (m+1)) : Γ ≤ F k i ⊆ᴮ F k j :=
    (f i).strictSuperlevel_mono (f j) _ (hf i j hij)
  have hValue (j : Fin (m+1)) :
      Γ ≤ μ (h.strictSuperlevel (cutMeshValue (m+1) (j.val+1))) =ᴮ countableCutSup (fun n => μ (F j n)) :=
    bSet.bv_trans ((le_inf le_rfl (strictSuperlevel_countableSup f hσ _)).trans (law.ext _ _))
      (law.from_below hσ (F j) le_rfl (hF j) (fun i k hik => hMono i k hik j))
  have hMass (i j : ℕ) (hij : i ≤ j) (k : Fin (m+1)) : Γ ≤ μ (F k i) ⊆ᴮ μ (F k j) :=
    law.mono_of_subset le_rfl (hF k i) (hF k j) (hMono i j hij k)
  have hSum := bSet.bv_trans (finiteCutSum_congr _ _ _ hValue)
    (finiteCutSum_countableCutSup_of_monotone (m+1) (fun n j => μ (F j n)) hMass)
  have hp : 0 < (1 / (m+1 : ℕ) : ℚ) := by positivity
  exact bSet.bv_trans (scaleCut_congr _ hSum)
    (le_top.trans (scaleCut_countableCutSup _ hp _))

/-- Integral by lower sums of strict rational levels. -/
def namedIntegral (f : NamedUnitTrainingScore Γ X σ) (μ : bSet B → bSet B) : bSet B :=
  countableCutSup (f.strictLayerSum μ)

theorem strictLayerSum_unit (f : NamedUnitTrainingScore Γ X σ) {μ : bSet B → bSet B}
    (law : NamedFiniteCutLaw Γ X σ μ) (m : ℕ) :
    Γ ≤ f.strictLayerSum μ m ∈ᴮ roundedCutCarrier B ∧
      Γ ≤ checkedCut 0 ⊆ᴮ f.strictLayerSum μ m ∧
      Γ ≤ f.strictLayerSum μ m ⊆ᴮ checkedCut 1 := by
  let t := m+1
  let a : ℚ := 1 / t
  let F : Fin t → bSet B := fun j => f.strictSuperlevel (cutMeshValue t (j.val+1))
  have ht (j : Fin t) : Γ ≤ F j ∈ᴮ σ := f.strictSuperlevel_measurable (cutMeshValue t (j.val+1)) law.sigma
  have hLo := finiteCutSum_mono t (fun _ => checkedCut 0) (fun j => μ (F j))
    (fun j => (le_inf le_rfl (ht j)).trans (law.nonnegative _))
  have hHi := finiteCutSum_mono t (fun j => μ (F j)) (fun _ => checkedCut 1)
    (fun j => (le_inf le_rfl (ht j)).trans (law.bounded _))
  have hL : Γ ≤ scaleCut a (finiteCutSum t (fun _ => checkedCut 0)) =ᴮ checkedCut 0 := by
    have hS : (⊤ : B) ≤ finiteCutSum t (fun _ => checkedCut 0) =ᴮ checkedCut 0 :=
      (finiteCutSum_checked t (fun _ => 0)).trans_eq (by simp)
    refine bSet.bv_trans (scaleCut_congr _ (le_top.trans hS)) ?_
    simpa using (le_top.trans (scaleCut_checked (B := B) a 0 (by unfold a; positivity)))
  have hU : Γ ≤ scaleCut a (finiteCutSum t (fun _ => checkedCut 1)) =ᴮ checkedCut 1 := by
    have hS : (⊤ : B) ≤ finiteCutSum t (fun _ => checkedCut 1) =ᴮ checkedCut t :=
      (finiteCutSum_checked t (fun _ => 1)).trans_eq (by simp)
    refine bSet.bv_trans (scaleCut_congr _ (le_top.trans hS)) ?_
    have hOne : a * (t : ℚ) = 1 := by
      unfold a
      have htQ : (t : ℚ) ≠ 0 := by unfold t; positivity
      exact div_mul_cancel₀ 1 htQ
    exact (le_top.trans (scaleCut_checked (B := B) a t (by unfold a; positivity))).trans_eq (by rw [hOne])
  exact ⟨scaleCut_typed _ (finiteCutSum_typed _ _ (fun j => (le_inf le_rfl (ht j)).trans (law.typed _))),
    bSet.bv_rw'' (ϕ := fun U => U ⊆ᴮ f.strictLayerSum μ m) hL (scaleCut_subset_mono a hLo) bSet.B_ext_subset_left,
    bSet.bv_rw'' (ϕ := fun U => f.strictLayerSum μ m ⊆ᴮ U) hU (scaleCut_subset_mono a hHi) bSet.B_ext_subset_right⟩

theorem namedIntegral_unit (f : NamedUnitTrainingScore Γ X σ) {μ : bSet B → bSet B}
    (law : NamedFiniteCutLaw Γ X σ μ) :
    Γ ≤ f.namedIntegral μ ∈ᴮ roundedCutCarrier B ∧
      Γ ≤ checkedCut 0 ⊆ᴮ f.namedIntegral μ ∧ Γ ≤ f.namedIntegral μ ⊆ᴮ checkedCut 1 :=
  countableCutSup_unit _ (fun n => (f.strictLayerSum_unit law n).1)
    (fun n => (f.strictLayerSum_unit law n).2.1) (fun n => (f.strictLayerSum_unit law n).2.2)

set_option maxHeartbeats 800000 in
/-- Monotone convergence for actual internal cut-valued scores under
a named countably additive probability. -/
theorem namedIntegral_countableSup (f : ℕ → NamedUnitTrainingScore Γ X σ)
    {μ : bSet B → bSet B} (law : NamedCountablyAdditiveCutCharge Γ σ μ)
    (hσ : Γ ≤ sigmaFamilyValue X σ)
    (hf : ∀ i j : ℕ, i ≤ j → ∀ z, Γ ⊓ (z ∈ᴮ X) ≤ (f i).value z ⊆ᴮ (f j).value z) :
    Γ ≤ (NamedUnitTrainingScore.countableSup f hσ).namedIntegral μ =ᴮ
      countableCutSup (fun n => (f n).namedIntegral μ) := by
  let g := NamedUnitTrainingScore.countableSup f hσ
  apply namedCut_eq_of_checked_mem (C := g.namedIntegral μ)
    (D := countableCutSup (fun n => (f n).namedIntegral μ))
    (le_top.trans (cutName_subset _)) (le_top.trans (cutName_subset _))
  intro q
  unfold namedIntegral
  simp only [countableCutSup_mem, inf_iSup_eq']
  rw [iSup_comm]
  apply iSup_congr
  intro m
  have he := strictLayerSum_countableSup f law hσ hf m
  rw [← inf_iSup_eq',← countableCutSup_mem]
  exact le_antisymm (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (inf_le_left.trans he) inf_le_right))
    (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl
      (bSet.bv_symm (inf_le_left.trans he)) inf_le_right))

end NamedUnitTrainingScore

#print axioms NamedUnitTrainingScore.namedIntegral_countableSup

end A4CH
