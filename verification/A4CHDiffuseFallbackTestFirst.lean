import A4CHDiffuseFallbackNull

/-! The diffuse branch has test-measure-zero fallback agreement for
almost every named training record, in the required test-first order.
The countable exceptional labels are the atoms of the test label law. -/

open Lattice A4Borel A4CodedNull
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedLabelFiber (X label y : bSet B) : bSet B :=
  bSet.subset.mk (u := X) (fun k => bSet.pair (X.func k) y ∈ᴮ label)

theorem namedLabelFiber_mem (X label y x : bSet B) :
    (x ∈ᴮ namedLabelFiber X label y) = (x ∈ᴮ X) ⊓ (bSet.pair x y ∈ᴮ label) :=
  comprehension_mem_value X _ bSet.B_ext_pair_mem_left x

private theorem namedLabelFiber_congr (X label : bSet B) {Γ : B} {y z : bSet B} (h : Γ ≤ y =ᴮ z) :
    Γ ≤ namedLabelFiber X label y =ᴮ namedLabelFiber X label z := by
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedLabelFiber_mem,namedLabelFiber_mem]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (inf_le_left.trans h) (inf_le_right.trans inf_le_right)).trans (bSet.B_ext_pair_mem_right y z))
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedLabelFiber_mem,namedLabelFiber_mem]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (inf_le_left.trans (bSet.bv_symm h)) (inf_le_right.trans inf_le_right)).trans (bSet.B_ext_pair_mem_right z y))

/-- Positive atoms of a fixed target's test label distribution, expressed
using the actual null ideal rather than an external pointwise probability. -/
def namedNonnullLabels (X Y label testNull : bSet B) : bSet B :=
  bSet.subset.mk (u := Y) (fun k => (namedLabelFiber X label (Y.func k) ∈ᴮ testNull)ᶜ)

theorem namedNonnullLabels_mem (X Y label testNull y : bSet B) :
    (y ∈ᴮ namedNonnullLabels X Y label testNull) = (y ∈ᴮ Y) ⊓ (namedLabelFiber X label y ∈ᴮ testNull)ᶜ :=
  comprehension_mem_value Y _ (bSet.B_ext_neg (h := bSet.B_ext_term (fun s => s ∈ᴮ testNull)
    (namedLabelFiber X label) bSet.B_ext_mem_left (namedLabelFiber_congr X label))) y

private theorem chosenDiffuseValue_label_ext (X atoms embed s : bSet B) (n : ℕ) :
    bSet.B_ext (fun y => chosenDiffuseValue X atoms embed s y n) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)))

private theorem namedDiffuseFailureTraining_label_ext (S X atoms embed s : bSet B) (n : ℕ) :
    bSet.B_ext (fun y => s ∈ᴮ namedDiffuseFailureTraining S X atoms embed y n) := by
  intro y z
  change (y =ᴮ z) ⊓ (s ∈ᴮ namedDiffuseFailureTraining S X atoms embed y n) ≤
    s ∈ᴮ namedDiffuseFailureTraining S X atoms embed z n
  rw [namedDiffuseFailureTraining_mem,namedDiffuseFailureTraining_mem]
  exact bSet.B_ext_inf bSet.B_ext_const (chosenDiffuseValue_label_ext X atoms embed s n) y z

def namedDiffuseFailureRelation (S X Y atoms embed : bSet B) (n : ℕ) : bSet B :=
  namedPairRelation Y S (fun y s => s ∈ᴮ namedDiffuseFailureTraining S X atoms embed y n)

theorem namedDiffuseFailureRelation_pair (S X Y atoms embed : bSet B) (n : ℕ) (y s : bSet B) :
    (bSet.pair y s ∈ᴮ namedDiffuseFailureRelation S X Y atoms embed n) =
      ((y ∈ᴮ Y) ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ namedDiffuseFailureTraining S X atoms embed y n) :=
  namedPairRelation_mem Y S _ (fun s => namedDiffuseFailureTraining_label_ext S X atoms embed s n)
    (fun _ => bSet.B_ext_mem_left) y s

/-- Remove only training records whose diffuse fallback hits an atom of
the test label law. This is an actual named training exception. -/
def namedDiffuseTrainingExceptional (S X Y atoms embed label testNull : bSet B) (n : ℕ) : bSet B :=
  namedBadUnion S (namedNonnullLabels X Y label testNull) (namedDiffuseFailureRelation S X Y atoms embed n)

theorem namedDiffuseTrainingExceptional_null {Γ : B}
    {S X Y atoms embed label inputNull trainNull testNull : bSet B} (n : ℕ)
    (hInput : Γ ≤ sigmaIdealClosureValue inputNull) (hTrain : Γ ≤ sigmaIdealClosureValue trainNull)
    (hInputEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ inputNull) (hTrainEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ trainNull)
    (hInj : Γ ≤ bSet.is_inj embed)
    (hSingleton : Γ ≤ ⨅ x : bSet B, ((x ∈ᴮ X) ⊓ (x ∈ᴮ atoms)ᶜ) ⟹ (({x} : bSet B) ∈ᴮ inputNull))
    (hMarginal : ∀ j : Fin n, Γ ≤ ⨅ C : bSet B, (C ∈ᴮ inputNull) ⟹
      (namedTrainingCoordinatePreimage S C j.val ∈ᴮ trainNull))
    (hCountable : Γ ≤ bSet.injects_into (namedNonnullLabels X Y label testNull) bSet.omega) :
    Γ ≤ namedDiffuseTrainingExceptional S X Y atoms embed label testNull n ∈ᴮ trainNull := by
  apply namedBadUnion_null hTrain hTrainEmpty hCountable
  apply le_iInf
  intro y
  rw [← deduction]
  apply le_iSup_of_le (namedDiffuseFailureTraining S X atoms embed y n)
  refine le_inf (inf_le_left.trans (namedDiffuseFailureTraining_null n hInput hTrain hInputEmpty hTrainEmpty
    hInj hSingleton hMarginal)) ?_
  apply le_iInf
  intro s
  rw [← deduction,namedDiffuseFailureRelation_pair]
  exact inf_le_right.trans (inf_le_right.trans inf_le_right)

theorem namedDiffuseOutput_testFiber_null {Γ : B} {S X Y atoms embed label testNull s y : bSet B}
    (n : ℕ) (hs : Γ ≤ s ∈ᴮ S) (hy : Γ ≤ y ∈ᴮ Y)
    (hOutput : Γ ≤ chosenDiffuseValue X atoms embed s y n)
    (hOff : Γ ≤ (s ∈ᴮ namedDiffuseTrainingExceptional S X Y atoms embed label testNull n)ᶜ) :
    Γ ≤ namedLabelFiber X label y ∈ᴮ testNull := by
  let C := namedLabelFiber X label y
  let U := namedNonnullLabels X Y label testNull
  let R := namedDiffuseFailureRelation S X Y atoms embed n
  change Γ ≤ C ∈ᴮ testNull
  rw [← compl_compl (C ∈ᴮ testNull)]
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  let Δ := Γ ⊓ (C ∈ᴮ testNull)ᶜ
  have hY : Δ ≤ y ∈ᴮ U := by
    change Δ ≤ y ∈ᴮ namedNonnullLabels X Y label testNull
    rw [namedNonnullLabels_mem]
    exact le_inf (inf_le_left.trans hy) inf_le_right
  have hR : Δ ≤ bSet.pair y s ∈ᴮ R := by
    change Δ ≤ bSet.pair y s ∈ᴮ namedDiffuseFailureRelation S X Y atoms embed n
    rw [namedDiffuseFailureRelation_pair,namedDiffuseFailureTraining_mem]
    exact le_inf (le_inf (inf_le_left.trans hy) (inf_le_left.trans hs))
      (le_inf (inf_le_left.trans hs) (inf_le_left.trans hOutput))
  have hEx : Δ ≤ s ∈ᴮ namedBadUnion S U R := by
    rw [namedBadUnion_mem]
    exact le_inf (inf_le_left.trans hs) (le_iSup_of_le y (le_inf hY hR))
  exact (le_inf hEx (inf_le_left.trans hOff)).trans_eq inf_compl_eq_bot

def namedDiffuseFallbackTestSuccess (X Y atoms embed label default s : bSet B) (n : ℕ) : bSet B :=
  bSet.subset.mk (u := X) (fun k =>
    ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ ((bSet.pair (X.func k) y ∈ᴮ label) ⊓
      diffuseFallbackValue X atoms embed default s y n))

theorem namedDiffuseFallbackTestSuccess_mem (X Y atoms embed label default s : bSet B) (n : ℕ) (x : bSet B) :
    (x ∈ᴮ namedDiffuseFallbackTestSuccess X Y atoms embed label default s n) =
      (x ∈ᴮ X) ⊓ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ ((bSet.pair x y ∈ᴮ label) ⊓
        diffuseFallbackValue X atoms embed default s y n) :=
  comprehension_mem_value X _ (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_inf bSet.B_ext_pair_mem_left bSet.B_ext_const))) x

/-- Test-first agreement on the diffuse branch is null at each good
training record. There is no switch in the order of the two integrals. -/
theorem namedDiffuseFallbackTestSuccess_null {Γ : B}
    {S X Y atoms embed label default s testNull : bSet B} (n : ℕ)
    (hN : Γ ≤ sigmaIdealClosureValue testNull)
    (hS : Γ ≤ bSet.is_func s) (hE : Γ ≤ bSet.is_func' X Y embed) (hD : Γ ≤ default ∈ᴮ Y)
    (hs : Γ ≤ s ∈ᴮ S) (hLive : Γ ≤ diffuseTrainingValue X atoms s n)
    (hOff : Γ ≤ (s ∈ᴮ namedDiffuseTrainingExceptional S X Y atoms embed label testNull n)ᶜ) :
    Γ ≤ namedDiffuseFallbackTestSuccess X Y atoms embed label default s n ∈ᴮ testNull := by
  have hT := diffuseFallbackValue_total (s := s) (atoms := atoms) n (hE.trans inf_le_right) hD
  obtain ⟨y,hy⟩ := bSet.exists_convert hT
    (bSet.B_ext_inf bSet.B_ext_mem_left (diffuseFallbackValue_ext_label X atoms embed default s n))
  have hOut : Γ ≤ chosenDiffuseValue X atoms embed s y n := by
    have hm := namedDiffuseFailureTraining_lookup n hs hLive (hy.trans inf_le_right)
    exact (hm.trans_eq (namedDiffuseFailureTraining_mem S X atoms embed y n s)).trans inf_le_right
  have hFiber := namedDiffuseOutput_testFiber_null n hs (hy.trans inf_le_left) hOut hOff
  let T := namedDiffuseFallbackTestSuccess X Y atoms embed label default s n
  let F := namedLabelFiber X label y
  have hSub : Γ ≤ T ⊆ᴮ F := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedDiffuseFallbackTestSuccess_mem,namedLabelFiber_mem,inf_iSup_eq',inf_iSup_eq']
    apply iSup_le
    intro z
    let Δ := Γ ⊓ ((x ∈ᴮ X) ⊓ ((z ∈ᴮ Y) ⊓ ((bSet.pair x z ∈ᴮ label) ⊓
      diffuseFallbackValue X atoms embed default s z n)))
    have hΓ : Δ ≤ Γ := inf_le_left
    have he : Δ ≤ z =ᴮ y := diffuseFallbackValue_single n (hΓ.trans hS) (hΓ.trans (hE.trans inf_le_left))
      (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))) (hΓ.trans (hy.trans inf_le_right))
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf he (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))).trans
        (bSet.B_ext_pair_mem_right z y))
  exact (le_inf (((hN.trans inf_le_left).trans (iInf_le _ F)).trans (iInf_le _ T))
    (le_inf hFiber hSub)).trans bv_imp_elim

#print axioms namedDiffuseTrainingExceptional_null
#print axioms namedDiffuseFallbackTestSuccess_null

end A4CH
