import A4CHNamedRectangleScore

/-! Exact numerical layer sums of an actual named rectangle score. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem local_rationalTag_congr {D : B} {a b : bSet B} (q : ℚ) (h : D ≤ a =ᴮ b) :
    D ⊓ (rationalTag q ∈ᴮ a) = D ⊓ (rationalTag q ∈ᴮ b) := by
  apply le_antisymm
  · exact le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (inf_le_left.trans h) inf_le_right)
  · exact le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans h)) inf_le_right)

private theorem local_twoBands_eq {D a x y : B}
    (h₁ : (D ⊓ a) ⊓ x = (D ⊓ a) ⊓ y) (h₀ : (D ⊓ aᶜ) ⊓ x = (D ⊓ aᶜ) ⊓ y) :
    D ⊓ x = D ⊓ y := by
  have he (v : B) : ((D ⊓ a) ⊓ v) ⊔ ((D ⊓ aᶜ) ⊓ v) = D ⊓ v := by
    rw [← inf_sup_right,← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [← he x,h₁,h₀,he]

set_option maxHeartbeats 1400000 in
/-- At a nonnegative threshold, the strict level event of the actual
rectangle score is the horizontal event on the condition where the test
mass is above threshold, and is empty on the other condition. -/
theorem namedRectangle_strictSuperlevel_eq_band {Γ : B} {S X σ τ A C graph nulls : bSet B}
    (f : NamedUnitTrainingScore Γ S σ) (ν : NamedProbabilityCutReading Γ X τ graph nulls)
    (hA : Γ ≤ A ⊆ᴮ S) (hC : Γ ≤ C ∈ᴮ τ)
    (hValue : ∀ s, f.value s = ν.mass (namedRelationSection X (bSet.prod A C) s))
    (q : ℚ) (hq : 0 ≤ q) :
    Γ ≤ f.strictSuperlevel q =ᴮ namedEventOnBand A (rationalTag q ∈ᴮ ν.mass C) := by
  apply namedEvent_eq_of_mem
  intro s
  let D := Γ ⊓ (s ∈ᴮ S)
  let a := s ∈ᴮ A
  let b := rationalTag q ∈ᴮ ν.mass C
  have hSuperSub : (Γ ⊓ (s ∈ᴮ f.strictSuperlevel q)) ≤ s ∈ᴮ S :=
    bSet.mem_of_mem_subset (le_top.trans (f.strictSuperlevel_subset q)) inf_le_right
  have hBandSub : (Γ ⊓ (s ∈ᴮ namedEventOnBand A b)) ≤ s ∈ᴮ S := by
    rw [namedEventOnBand_mem]
    exact bSet.mem_of_mem_subset (inf_le_left.trans hA) (inf_le_right.trans inf_le_left)
  calc
    _ = D ⊓ (s ∈ᴮ f.strictSuperlevel q) := by
      rw [inf_right_comm,inf_eq_left.mpr hSuperSub]
    _ = D ⊓ (s ∈ᴮ namedEventOnBand A b) := by
      rw [f.strictSuperlevel_mem,namedEventOnBand_mem]
      change D ⊓ (rationalTag q ∈ᴮ f.value s) = D ⊓ (a ⊓ b)
      apply local_twoBands_eq (a := a)
      · have hs : D ⊓ a ≤ namedRelationSection X (bSet.prod A C) s =ᴮ C :=
          namedRectangle_section_on A C X s inf_le_right
            (inf_le_left.trans (inf_le_left.trans (sigmaEvent_subset ν.finite.sigma hC)))
        have ht : D ⊓ a ≤ f.value s =ᴮ ν.mass C := by
          rw [hValue]
          exact (le_inf (inf_le_left.trans inf_le_left) hs).trans (ν.finite.congr _ _)
        exact (local_rationalTag_congr q ht).trans (by rw [← inf_assoc,inf_right_idem])
      · have hs : D ⊓ aᶜ ≤ namedRelationSection X (bSet.prod A C) s =ᴮ (∅ : bSet B) :=
          namedRectangle_section_off A C X s inf_le_right
        have ht : D ⊓ aᶜ ≤ f.value s =ᴮ checkedCut 0 := by
          rw [hValue]
          exact bSet.bv_trans ((le_inf (inf_le_left.trans inf_le_left) hs).trans (ν.finite.congr _ _))
            (inf_le_left.trans (inf_le_left.trans ν.finite.empty))
        rw [local_rationalTag_congr q ht,checkedCut_mem,if_neg (not_lt_of_ge hq),inf_bot_eq,← inf_assoc,
          inf_assoc D,compl_inf_eq_bot,inf_bot_eq,bot_inf_eq]
    _ = _ := by
      rw [inf_right_comm,inf_eq_left.mpr hBandSub]

private theorem mass_eventOnBand_on {Γ D : B} {S σ : bSet B} {μ : bSet B → bSet B}
    (μLaw : NamedFiniteCutLaw Γ S σ μ) (hD : D ≤ Γ) (A : bSet B) (b : B) (hb : D ≤ b) :
    D ≤ μ (namedEventOnBand A b) =ᴮ μ A := by
  have he : D ≤ namedEventOnBand A b =ᴮ A := by
    apply namedEvent_eq_of_mem
    intro s
    rw [namedEventOnBand_mem,← inf_assoc,inf_eq_left.mpr (inf_le_left.trans hb)]
  exact (le_inf hD he).trans (μLaw.congr _ _)

private theorem mass_eventOnBand_off {Γ D : B} {S σ : bSet B} {μ : bSet B → bSet B}
    (μLaw : NamedFiniteCutLaw Γ S σ μ) (hD : D ≤ Γ) (A : bSet B) (b : B) (hb : D ≤ bᶜ) :
    D ≤ μ (namedEventOnBand A b) =ᴮ checkedCut 0 := by
  have he : D ≤ namedEventOnBand A b =ᴮ (∅ : bSet B) := by
    apply namedEvent_eq_of_mem
    intro s
    rw [namedEventOnBand_mem]
    apply le_antisymm ((le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans hb)).trans
      (inf_compl_eq_bot.le.trans bot_le))
    exact (bSet.bot_of_mem_empty inf_le_right).trans bot_le
  exact bSet.bv_trans ((le_inf hD he).trans (μLaw.congr _ _)) (hD.trans μLaw.empty)

private theorem finiteCutSum_scale_same {D : B} (n : ℕ) (P : bSet B) (a : Fin n → ℚ)
    (hP : D ≤ P ∈ᴮ roundedCutCarrier B) (ha : ∀ i, 0 ≤ a i) :
    D ≤ finiteCutSum n (fun i => scaleCut (a i) P) =ᴮ scaleCut (∑ i, a i) P := by
  induction n with
  | zero =>
    simp only [finiteCutSum,Finset.univ_eq_empty,Finset.sum_empty,scaleCut,lt_irrefl,if_false]
    exact bSet.bv_refl
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact bSet.bv_trans (addCut_congr bSet.bv_refl (ih (a ∘ Fin.succ) (fun i => ha i.succ)))
      (bSet.bv_symm (scaleCut_add_scalar _ _ (ha 0) (Finset.sum_nonneg (fun i _ => ha i.succ)) hP))

def rectangleLayerBand (m : ℕ) (C : bSet B) (mask : Fin (m+1) → Bool) : B :=
  ⨅ j : Fin (m+1), if mask j then (rationalTag (cutMeshValue (m+1) (j.val+1)) ∈ᴮ C)
    else (rationalTag (cutMeshValue (m+1) (j.val+1)) ∈ᴮ C)ᶜ

def rectangleLayerWeight (m : ℕ) (mask : Fin (m+1) → Bool) : ℚ :=
  (∑ i, if mask i then (1:ℚ) else 0) / (m+1:ℕ)

theorem rectangleLayerWeight_nonnegative (m : ℕ) (mask : Fin (m+1) → Bool) :
    0 ≤ rectangleLayerWeight m mask :=
  div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num) (by positivity)

theorem rectangleLayerBand_cover (m : ℕ) (C : bSet B) :
    (⊤ : B) ≤ ⨆ mask : Fin (m+1) → Bool, rectangleLayerBand m C mask := by
  let f (j : Fin (m+1)) (b : Bool) :=
    if b then (rationalTag (cutMeshValue (m+1) (j.val+1)) ∈ᴮ C)
    else (rationalTag (cutMeshValue (m+1) (j.val+1)) ∈ᴮ C)ᶜ
  exact (le_iInf (fun i => by simp [f,iSup_bool_eq])).trans (finite_choice_cover f)

set_option maxHeartbeats 1500000 in
/-- The exact finite layer sum under any complete grid test mask. -/
theorem namedRectangle_strictLayerSum_eq_scaled {Γ D : B} {S X σ τ A C graph nulls : bSet B}
    {μ : bSet B → bSet B} (μLaw : NamedFiniteCutLaw Γ S σ μ)
    (f : NamedUnitTrainingScore Γ S σ) (ν : NamedProbabilityCutReading Γ X τ graph nulls)
    (hA : Γ ≤ A ∈ᴮ σ) (hC : Γ ≤ C ∈ᴮ τ)
    (hValue : ∀ s, f.value s = ν.mass (namedRelationSection X (bSet.prod A C) s))
    (hD : D ≤ Γ) (m : ℕ) (mask : Fin (m+1) → Bool)
    (hMask : D ≤ rectangleLayerBand m (ν.mass C) mask) :
    D ≤ f.strictLayerSum μ m =ᴮ scaleCut (rectangleLayerWeight m mask) (μ A) := by
  let P := μ A
  let a (j : Fin (m+1)) : ℚ := if mask j then 1 else 0
  let q (j : Fin (m+1)) := cutMeshValue (m+1) (j.val+1)
  have hP : D ≤ P ∈ᴮ roundedCutCarrier B := (le_inf hD (hD.trans hA)).trans (μLaw.typed _)
  have hAt (j : Fin (m+1)) : D ≤ μ (f.strictSuperlevel (q j)) =ᴮ scaleCut (a j) P := by
    have hq : 0 ≤ q j := by unfold q cutMeshValue; positivity
    have hs := namedRectangle_strictSuperlevel_eq_band f ν (sigmaEvent_subset μLaw.sigma hA) hC hValue (q j) hq
    have he := (le_inf hD (hD.trans hs)).trans (μLaw.congr _ _)
    have hm := hMask.trans (iInf_le _ j)
    cases hh : mask j
    · have ho : D ≤ (rationalTag (q j) ∈ᴮ ν.mass C)ᶜ := by simpa only [rectangleLayerBand,hh,Bool.false_eq_true,if_false] using hm
      have hz : a j = 0 := by simp [a,hh]
      rw [hz,scaleCut,if_neg (lt_irrefl (0:ℚ))]
      exact bSet.bv_trans he (mass_eventOnBand_off μLaw hD A _ ho)
    · have ho : D ≤ rationalTag (q j) ∈ᴮ ν.mass C := by simpa only [rectangleLayerBand,hh,if_true] using hm
      have ha : a j = 1 := by simp [a,hh]
      rw [ha]
      exact bSet.bv_trans he (bSet.bv_trans (mass_eventOnBand_on μLaw hD A _ ho) (bSet.bv_symm (scaleCut_one hP)))
  have hs := bSet.bv_trans (finiteCutSum_congr _ _ _ hAt)
    (finiteCutSum_scale_same (m+1) P a hP (fun j => by unfold a; split_ifs <;> norm_num))
  have hp : 0 ≤ (1/(m+1 : ℕ) : ℚ) := by positivity
  have ha : 0 ≤ ∑ j, a j := Finset.sum_nonneg (fun j _ => by unfold a; split_ifs <;> norm_num)
  unfold NamedUnitTrainingScore.strictLayerSum
  refine bSet.bv_trans (scaleCut_congr _ hs) ?_
  have hMul := le_top.trans (scaleCut_mul (1/(m+1:ℕ)) (∑ j, a j) hp ha P) (a := D)
  have he : (1/(m+1:ℕ)) * (∑ j, a j) = rectangleLayerWeight m mask := by
    unfold rectangleLayerWeight a
    ring
  exact hMul.trans_eq (by rw [he])

#print axioms namedRectangle_strictSuperlevel_eq_band
#print axioms namedRectangle_strictLayerSum_eq_scaled

end A4CH
