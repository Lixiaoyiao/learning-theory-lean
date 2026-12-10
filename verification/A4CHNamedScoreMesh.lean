import A4CHNamedBayesPatterns
import A4CHNamedFiniteCutLaw
import A4CHCutApproximation

/-! Disjoint half-open rational cells of named training scores.
A common finite refinement is formed from actual measurable sublevels. -/

open A4BooleanReal A4Borel A4CodedNull Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- A training score and its named measurable strict rational sublevels.
The definition does not require a measurable joint success event. -/
structure NamedUnitTrainingScore (Γ : B) (S σ : bSet B) where
  value : bSet B → bSet B
  sublevel : ℚ → bSet B
  typed : ∀ s, Γ ⊓ (s ∈ᴮ S) ≤ value s ∈ᴮ roundedCutCarrier B
  nonnegative : ∀ s, Γ ⊓ (s ∈ᴮ S) ≤ checkedCut 0 ⊆ᴮ value s
  bounded : ∀ s, Γ ⊓ (s ∈ᴮ S) ≤ value s ⊆ᴮ checkedCut 1
  measurable : ∀ q, Γ ≤ sublevel q ∈ᴮ σ
  sublevelValue : ∀ q s,
    (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ sublevel q) =
      (Γ ⊓ (s ∈ᴮ S)) ⊓ (checkedCut q ⊆ᴮ value s)ᶜ

namespace NamedUnitTrainingScore

variable {Γ : B} {S σ : bSet B}

def meshCell (f : NamedUnitTrainingScore Γ S σ) (m j : ℕ) : bSet B :=
  namedRelativeInter S (f.sublevel (cutMeshValue m (j+1))) (namedRelativeComplement S (f.sublevel (cutMeshValue m j)))

theorem meshCell_measurable (f : NamedUnitTrainingScore Γ S σ) (hσ : Γ ≤ sigmaFamilyValue S σ) (m j : ℕ) :
    Γ ≤ f.meshCell m j ∈ᴮ σ :=
  namedRelativeInter_sigma hσ (f.measurable _) (namedRelativeComplement_sigma hσ (f.measurable _))

private theorem localInf {D a b a' b' : B} (ha : D ⊓ a = D ⊓ a') (hb : D ⊓ b = D ⊓ b') :
    D ⊓ (a ⊓ b) = D ⊓ (a' ⊓ b') := by
  calc
    D ⊓ (a ⊓ b) = (D ⊓ a) ⊓ b := (inf_assoc _ _ _).symm
    _ = (D ⊓ a') ⊓ b := congrArg (· ⊓ b) ha
    _ = (D ⊓ b) ⊓ a' := inf_right_comm _ _ _
    _ = (D ⊓ b') ⊓ a' := congrArg (· ⊓ a') hb
    _ = _ := by rw [inf_assoc,inf_comm b' a']

private theorem localCompl {D a b : B} (h : D ⊓ a = D ⊓ b) : D ⊓ aᶜ = D ⊓ bᶜ := by
  have he (x : B) : D ⊓ (D ⊓ x)ᶜ = D ⊓ xᶜ := by rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  rw [← he a,← he b,h]

theorem meshCell_mem_on (f : NamedUnitTrainingScore Γ S σ) (m j : ℕ) (s : bSet B) :
    (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ f.meshCell m j) =
      (Γ ⊓ (s ∈ᴮ S)) ⊓ ((checkedCut (cutMeshValue m j) ⊆ᴮ f.value s) ⊓
        (checkedCut (cutMeshValue m (j+1)) ⊆ᴮ f.value s)ᶜ) := by
  let D := Γ ⊓ (s ∈ᴮ S)
  let a := s ∈ᴮ f.sublevel (cutMeshValue m (j+1))
  let b := s ∈ᴮ f.sublevel (cutMeshValue m j)
  have hS : D ≤ s ∈ᴮ S := inf_le_right
  have he : D ⊓ (s ∈ᴮ f.meshCell m j) = D ⊓ (a ⊓ bᶜ) := by
    unfold meshCell
    rw [namedRelativeInter_mem,namedRelativeComplement_mem]
    change D ⊓ ((s ∈ᴮ S) ⊓ (a ⊓ ((s ∈ᴮ S) ⊓ bᶜ))) = D ⊓ (a ⊓ bᶜ)
    apply le_antisymm
    · exact le_inf inf_le_left (le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left))
        (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))))
    · exact le_inf inf_le_left (le_inf (inf_le_left.trans hS)
        (le_inf (inf_le_right.trans inf_le_left) (le_inf (inf_le_left.trans hS) (inf_le_right.trans inf_le_right))))
  have hb := localCompl (f.sublevelValue (cutMeshValue m j) s)
  rw [compl_compl] at hb
  exact he.trans ((localInf (f.sublevelValue (cutMeshValue m (j+1)) s) hb).trans (by rw [inf_comm _ (checkedCut (cutMeshValue m j) ⊆ᴮ f.value s)]))

theorem meshCell_subset (f : NamedUnitTrainingScore Γ S σ) (m j : ℕ) :
    (⊤ : B) ≤ f.meshCell m j ⊆ᴮ S := bSet.subset.mk_subset

theorem meshCell_at {Δ : B} (f : NamedUnitTrainingScore Γ S σ) (m j : ℕ) (s : bSet B)
    (hΓ : Δ ≤ Γ) (h : Δ ≤ s ∈ᴮ f.meshCell m j) :
    Δ ≤ (checkedCut (cutMeshValue m j) ⊆ᴮ f.value s) ⊓
      (checkedCut (cutMeshValue m (j+1)) ⊆ᴮ f.value s)ᶜ := by
  have hs := bSet.mem_of_mem_subset (le_top.trans (f.meshCell_subset m j)) h
  exact ((le_inf (le_inf hΓ hs) h).trans_eq (f.meshCell_mem_on m j s)).trans inf_le_right

theorem meshCell_cover (f : NamedUnitTrainingScore Γ S σ) (m : ℕ) (hm : 0 < m) (s : bSet B) :
    Γ ⊓ (s ∈ᴮ S) ≤ ⨆ j : Fin (m+1), s ∈ᴮ f.meshCell m j.val := by
  let D := Γ ⊓ (s ∈ᴮ S)
  let w (j : ℕ) := checkedCut (cutMeshValue m j) ⊆ᴮ f.value s
  have h0 : D ≤ w 0 := by
    unfold w cutMeshValue
    simpa only [Nat.cast_zero,zero_div] using f.nonnegative s
  have hN : D ≤ (w (m+1))ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
    have he : ¬ cutMeshValue m (m+1) ≤ 1 := by
      unfold cutMeshValue
      rw [not_le,lt_div_iff₀ hmQ,one_mul,Nat.cast_add,Nat.cast_one]
      exact lt_add_one _
    exact (bSet.subset_trans' (inf_le_right : D ⊓ w (m+1) ≤ w (m+1))
      (inf_le_left.trans (f.bounded s))).trans_eq
      ((checkedCut_subset_checked (B := B) (cutMeshValue m (m+1)) 1).trans (if_neg he))
  refine (le_inf le_rfl ((le_inf h0 hN).trans (finite_boolean_bracket w (m+1)))).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro j
  exact le_iSup_of_le j ((f.meshCell_mem_on m j.val s).ge.trans inf_le_right)

theorem meshCell_disjoint (f : NamedUnitTrainingScore Γ S σ) (m : ℕ) (hm : 0 < m)
    {j k : ℕ} (hne : j ≠ k) :
    Γ ≤ namedDisjointValue (f.meshCell m j) (f.meshCell m k) := by
  apply le_iInf
  intro s
  rw [← deduction]
  let D := Γ ⊓ ((s ∈ᴮ f.meshCell m j) ⊓ (s ∈ᴮ f.meshCell m k))
  have hJ := f.meshCell_at m j s (inf_le_left : D ≤ Γ) (inf_le_right.trans inf_le_left)
  have hK := f.meshCell_at m k s (inf_le_left : D ≤ Γ) (inf_le_right.trans inf_le_right)
  have step {l r : ℕ} (h : l < r) :
      (⊤ : B) ≤ checkedCut (cutMeshValue m (l+1)) ⊆ᴮ checkedCut (cutMeshValue m r) := by
    have he : cutMeshValue m (l+1) ≤ cutMeshValue m r := by
      unfold cutMeshValue
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    rw [checkedCut_subset_checked,if_pos he]
  rcases lt_or_gt_of_ne hne with h | h
  · have hL := bSet.subset_trans' (le_top.trans (step h)) (hK.trans inf_le_left)
    exact (le_inf hL (hJ.trans inf_le_right)).trans inf_compl_eq_bot.le
  · have hL := bSet.subset_trans' (le_top.trans (step h)) (hJ.trans inf_le_left)
    exact (le_inf hL (hK.trans inf_le_right)).trans inf_compl_eq_bot.le

end NamedUnitTrainingScore

#print axioms NamedUnitTrainingScore.meshCell_mem_on
#print axioms NamedUnitTrainingScore.meshCell_cover
#print axioms NamedUnitTrainingScore.meshCell_disjoint

end A4CH
