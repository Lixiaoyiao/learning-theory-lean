import A4CHNamedIntegralGrid
import A4CHNamedScoreRiskWitness

/-! Exact additivity of the named strict-layer integral. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem unweighted_bool_cut_pair {G : B} (U V : bSet B)
    (hu : G ≤ U ∈ᴮ roundedCutCarrier B) (hv : G ≤ V ∈ᴮ roundedCutCarrier B) :
    G ≤ finiteWeightedCut (fun _ : Bool => 1) (fun b => if b then V else U) =ᴮ addCut U V := by
  let C (b : Bool) := if b then V else U
  let w (b : Bool) : ℚ := if b = false then 1 else 0
  let v (b : Bool) : ℚ := if b = true then 1 else 0
  have hh : (fun b => w b + v b) = fun _ => 1 := by funext b; cases b <;> norm_num [w,v]
  have hC (b : Bool) : G ≤ C b ∈ᴮ roundedCutCarrier B := by cases b <;> assumption
  have he := finiteWeightedCut_add_coefficients w v C
    (fun b => by cases b <;> norm_num [w]) (fun b => by cases b <;> norm_num [v]) hC
  rw [hh] at he
  have hU : G ≤ finiteWeightedCut w C =ᴮ U :=
    bSet.bv_trans (finiteWeightedCut_single false 1 C hu) (scaleCut_one hu)
  have hV : G ≤ finiteWeightedCut v C =ᴮ V :=
    bSet.bv_trans (finiteWeightedCut_single true 1 C hv) (scaleCut_one hv)
  exact bSet.bv_trans he (addCut_congr hU hV)

private theorem unweighted_unit_cut {G : B} (U : bSet B)
    (hu : G ≤ U ∈ᴮ roundedCutCarrier B) :
    G ≤ finiteWeightedCut (fun _ : Unit => 1) (fun _ => U) =ᴮ U :=
  finiteWeightedCut_const _ _ (fun _ => zero_le_one) (by simp) hu

variable {Γ : B} {X σ : bSet B} {μ : bSet B → bSet B}

private abbrev lowerScoreMesh (f : NamedUnitTrainingScore Γ X σ) (m : ℕ) : bSet B :=
  namedScoreGridSum f μ m (fun j => cutMeshValue m j.val)

private abbrev upperScoreMesh (f : NamedUnitTrainingScore Γ X σ) (m : ℕ) : bSet B :=
  namedScoreGridSum f μ m (fun j => cutMeshValue m (j.val+1))

private theorem scoreMesh_typed (law : NamedFiniteCutLaw Γ X σ μ) (f : NamedUnitTrainingScore Γ X σ)
    (m : ℕ) (w : Fin (m+1) → ℚ) :
    Γ ≤ namedScoreGridSum f μ m w ∈ᴮ roundedCutCarrier B :=
  finiteWeightedCut_typed _ _ (fun j => (le_inf le_rfl (f.meshCell_measurable law.sigma m j.val)).trans (law.typed _))

set_option maxHeartbeats 2000000 in
private theorem namedIntegral_mesh_sum_compare (f g h : NamedUnitTrainingScore Γ X σ)
    (law : NamedFiniteCutLaw Γ X σ μ)
    (hSum : ∀ s, Γ ⊓ (s ∈ᴮ X) ≤ addCut (f.value s) (g.value s) =ᴮ h.value s)
    (m : ℕ) (hm : 0 < m) :
    Γ ≤ (addCut (lowerScoreMesh (μ := μ) f m) (lowerScoreMesh (μ := μ) g m) ⊆ᴮ upperScoreMesh (μ := μ) h m) ⊓
      (lowerScoreMesh (μ := μ) h m ⊆ᴮ addCut (upperScoreMesh (μ := μ) f m) (upperScoreMesh (μ := μ) g m)) := by
  let F : Bool → NamedUnitTrainingScore Γ X σ := fun b => if b then g else f
  let H : Unit → NamedUnitTrainingScore Γ X σ := fun _ => h
  let u (b : Bool) : ℚ := 1
  let v (_ : Unit) : ℚ := 1
  have hF (s : bSet B) : Γ ⊓ (s ∈ᴮ X) ≤ finiteWeightedCut u (fun i => (F i).value s) =ᴮ
      addCut (f.value s) (g.value s) := by
    have he : (fun i => (F i).value s) = fun i : Bool => if i then g.value s else f.value s := by
      funext i
      cases i <;> rfl
    rw [he]
    exact unweighted_bool_cut_pair _ _ (f.typed s) (g.typed s)
  have hH (s : bSet B) : Γ ⊓ (s ∈ᴮ X) ≤ finiteWeightedCut v (fun i => (H i).value s) =ᴮ h.value s :=
    unweighted_unit_cut _ (h.typed s)
  have hLeft (s : bSet B) : (Γ ⊓ (s ∈ᴮ X)) ⊓ (s ∈ᴮ (∅ : bSet B))ᶜ ≤
      finiteWeightedCut u (fun i => (F i).value s) ⊆ᴮ finiteWeightedCut v (fun i => (H i).value s) := by
    have he := bSet.bv_trans (hF s) (bSet.bv_trans (hSum s) (bSet.bv_symm (hH s)))
    exact inf_le_left.trans (he.trans ((bSet.subset_subset_of_eq _ _).trans inf_le_left))
  have hRight (s : bSet B) : (Γ ⊓ (s ∈ᴮ X)) ⊓ (s ∈ᴮ (∅ : bSet B))ᶜ ≤
      finiteWeightedCut v (fun i => (H i).value s) ⊆ᴮ finiteWeightedCut u (fun i => (F i).value s) := by
    have he := bSet.bv_trans (hF s) (bSet.bv_trans (hSum s) (bSet.bv_symm (hH s)))
    exact inf_le_left.trans (he.trans ((bSet.subset_subset_of_eq _ _).trans inf_le_right))
  let l (j : Fin (m+1)) := cutMeshValue m j.val
  let k (j : Fin (m+1)) := cutMeshValue m (j.val+1)
  have hLU : Γ ≤ finiteWeightedCut u (fun i => namedScoreGridSum (F i) μ m l) ⊆ᴮ
      finiteWeightedCut v (fun i => namedScoreGridSum (H i) μ m k) :=
    weightedScoreGrid_lower_le_upper (Sum.elim F H) u v (fun _ => zero_le_one) (fun _ => zero_le_one)
      law ∅ law.empty_mem law.empty hLeft m hm
  have hRU : Γ ≤ finiteWeightedCut v (fun i => namedScoreGridSum (H i) μ m l) ⊆ᴮ
      finiteWeightedCut u (fun i => namedScoreGridSum (F i) μ m k) :=
    weightedScoreGrid_lower_le_upper (Sum.elim H F) v u (fun _ => zero_le_one) (fun _ => zero_le_one)
      law ∅ law.empty_mem law.empty hRight m hm
  have hPair (w : Fin (m+1) → ℚ) :
      Γ ≤ finiteWeightedCut u (fun i => namedScoreGridSum (F i) μ m w) =ᴮ
        addCut (namedScoreGridSum f μ m w) (namedScoreGridSum g μ m w) := by
    have he : (fun i => namedScoreGridSum (F i) μ m w) =
        fun i : Bool => if i then namedScoreGridSum g μ m w else namedScoreGridSum f μ m w := by
      funext i
      cases i <;> rfl
    rw [he]
    exact unweighted_bool_cut_pair _ _ (scoreMesh_typed law f m w) (scoreMesh_typed law g m w)
  have hOne (w : Fin (m+1) → ℚ) :
      Γ ≤ finiteWeightedCut v (fun i => namedScoreGridSum (H i) μ m w) =ᴮ namedScoreGridSum h μ m w :=
    unweighted_unit_cut _ (scoreMesh_typed law h m w)
  have hL : Γ ≤ addCut (namedScoreGridSum f μ m l) (namedScoreGridSum g μ m l) ⊆ᴮ
      finiteWeightedCut v (fun i => namedScoreGridSum (H i) μ m k) :=
    bSet.bv_rw'' (hPair l) hLU bSet.B_ext_subset_left
  have hR : Γ ≤ namedScoreGridSum h μ m l ⊆ᴮ
      finiteWeightedCut u (fun i => namedScoreGridSum (F i) μ m k) :=
    bSet.bv_rw'' (hOne l) hRU bSet.B_ext_subset_left
  exact le_inf (bSet.bv_rw'' (hOne k) hL bSet.B_ext_subset_right)
    (bSet.bv_rw'' (hPair k) hR bSet.B_ext_subset_right)

private theorem addCut_checked_slacks (A C : bSet B) (a c : ℚ) :
    (⊤ : B) ≤ addCut (addCut A (checkedCut a)) (addCut C (checkedCut c)) =ᴮ
      addCut (addCut A C) (checkedCut (a+c)) := by
  let P : bSet B := checkedCut a
  let Q : bSet B := checkedCut c
  have h₁ := addCut_assoc A P (addCut C Q)
  have h₂ := bSet.bv_trans (bSet.bv_symm (addCut_assoc P C Q))
    (bSet.bv_trans (addCut_congr (addCut_comm P C) bSet.bv_refl) (addCut_assoc C P Q))
  exact bSet.bv_trans h₁ (bSet.bv_trans (addCut_congr bSet.bv_refl h₂)
    (bSet.bv_trans (bSet.bv_symm (addCut_assoc A C (addCut P Q)))
      (addCut_congr bSet.bv_refl (addCut_checked a c))))

private theorem addCut_assoc_checked_slack (A : bSet B) (a c : ℚ) :
    (⊤ : B) ≤ addCut (addCut A (checkedCut a)) (checkedCut c) =ᴮ addCut A (checkedCut (a+c)) :=
  bSet.bv_trans (addCut_assoc _ _ _) (addCut_congr bSet.bv_refl (addCut_checked a c))

set_option maxHeartbeats 2600000 in
/-- When the pointwise sum is itself a bounded score with measurable
sublevels, its named integral is exactly the sum of the two integrals. -/
theorem NamedUnitTrainingScore.namedIntegral_add_of_pointwise (f g h : NamedUnitTrainingScore Γ X σ)
    (law : NamedFiniteCutLaw Γ X σ μ) (one : Γ ≤ μ X =ᴮ checkedCut 1)
    (hSum : ∀ s, Γ ⊓ (s ∈ᴮ X) ≤ addCut (f.value s) (g.value s) =ᴮ h.value s) :
    Γ ≤ addCut (f.namedIntegral μ) (g.namedIntegral μ) =ᴮ h.namedIntegral μ := by
  let I (k : NamedUnitTrainingScore Γ X σ) := k.namedIntegral μ
  let M := addCut (I f) (I g)
  let H := I h
  have ht (k : NamedUnitTrainingScore Γ X σ) : Γ ≤ I k ∈ᴮ roundedCutCarrier B :=
    (k.namedIntegral_unit law).1
  have hMt : Γ ≤ M ∈ᴮ roundedCutCarrier B := addCut_typed (ht f) (ht g)
  have hHt : Γ ≤ H ∈ᴮ roundedCutCarrier B := ht h
  have hBoth (m : ℕ) (hm : 0 < m) :
      (Γ ≤ M ⊆ᴮ addCut H (checkedCut (3*(1/(m:ℚ))))) ∧
        Γ ≤ H ⊆ᴮ addCut M (checkedCut (3*(1/(m:ℚ)))) := by
    let L (s : NamedUnitTrainingScore Γ X σ) := lowerScoreMesh (μ := μ) s m
    let U (s : NamedUnitTrainingScore Γ X σ) := upperScoreMesh (μ := μ) s m
    let δ : ℚ := 1/m
    let F := addCut (L f) (L g)
    let Y := addCut (U f) (U g)
    have hGrid (s : NamedUnitTrainingScore Γ X σ) :
        Γ ≤ (L s ⊆ᴮ I s) ⊓ (I s ⊆ᴮ U s) := s.namedIntegral_grid_bounds law one m hm
    have hU (s : NamedUnitTrainingScore Γ X σ) : Γ ≤ U s =ᴮ addCut (L s) (checkedCut δ) :=
      namedScoreGridSum_upper_eq_add_lower s law one m hm
    have hXY : Γ ≤ Y =ᴮ addCut F (checkedCut (δ+δ)) :=
      bSet.bv_trans (addCut_congr (hU f) (hU g)) (le_top.trans (addCut_checked_slacks _ _ δ δ))
    have hCompare : Γ ≤ (F ⊆ᴮ U h) ⊓ (L h ⊆ᴮ Y) := namedIntegral_mesh_sum_compare f g h law hSum m hm
    have hLM : Γ ≤ F ⊆ᴮ M := addCut_subset_mono ((hGrid f).trans inf_le_left) ((hGrid g).trans inf_le_left)
    have hMY : Γ ≤ M ⊆ᴮ Y := addCut_subset_mono ((hGrid f).trans inf_le_right) ((hGrid g).trans inf_le_right)
    have hFU : Γ ≤ F ⊆ᴮ addCut (L h) (checkedCut δ) :=
      bSet.bv_rw'' (hU h) (hCompare.trans inf_le_left) bSet.B_ext_subset_right
    have hLY : Γ ≤ L h ⊆ᴮ addCut F (checkedCut (δ+δ)) :=
      bSet.bv_rw'' hXY (hCompare.trans inf_le_right) bSet.B_ext_subset_right
    have h1 : Γ ≤ M ⊆ᴮ addCut (addCut (L h) (checkedCut δ)) (checkedCut (δ+δ)) :=
      bSet.subset_trans' (bSet.bv_rw'' hXY hMY bSet.B_ext_subset_right)
        (addCut_subset_mono hFU bSet.subset_self)
    have h2 : Γ ≤ H ⊆ᴮ addCut (addCut F (checkedCut (δ+δ))) (checkedCut δ) :=
      bSet.subset_trans' (bSet.bv_rw'' (hU h) ((hGrid h).trans inf_le_right) bSet.B_ext_subset_right)
        (addCut_subset_mono hLY bSet.subset_self)
    have h3a : δ+(δ+δ) = 3*(1/(m:ℚ)) := by unfold δ; ring
    have h3b : δ+δ+δ = 3*(1/(m:ℚ)) := by unfold δ; ring
    exact ⟨bSet.subset_trans'
      (bSet.bv_rw'' (le_top.trans ((addCut_assoc_checked_slack (L h) δ (δ+δ)).trans_eq (by rw [h3a])))
        h1 bSet.B_ext_subset_right)
      (addCut_subset_mono ((hGrid h).trans inf_le_left) bSet.subset_self),
      bSet.subset_trans'
      (bSet.bv_rw'' (le_top.trans ((addCut_assoc_checked_slack F (δ+δ) δ).trans_eq (by rw [h3b])))
        h2 bSet.B_ext_subset_right) (addCut_subset_mono hLM bSet.subset_self)⟩
  have hSmall (ε : ℚ) (hε : 0 < ε) : ∃ m : ℕ, 0 < m ∧ 3*(1/(m:ℚ)) ≤ ε := by
    have hb : 0 < ε/3 := by positivity
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hb
    have hn' : (1/((n+1:ℕ):ℚ)) < ε/3 := by simpa only [Nat.cast_add,Nat.cast_one] using hn
    exact ⟨n+1,Nat.succ_pos n,by linarith⟩
  apply bSet.subset_ext
  · apply namedCutSlackLE_of_arbitrarily_small hMt hHt
    intro ε hε
    obtain ⟨m,hm,he⟩ := hSmall ε hε
    exact namedCutSlackLE_mono hHt he (namedCutSlackLE_of_subset_add_checked hHt (hBoth m hm).1)
  · apply namedCutSlackLE_of_arbitrarily_small hHt hMt
    intro ε hε
    obtain ⟨m,hm,he⟩ := hSmall ε hε
    exact namedCutSlackLE_mono hMt he (namedCutSlackLE_of_subset_add_checked hMt (hBoth m hm).2)

#print axioms NamedUnitTrainingScore.namedIntegral_add_of_pointwise

end A4CH

