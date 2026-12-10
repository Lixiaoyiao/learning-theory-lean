import A4CHDiffuseFallback

/-! An injective label map has null diffuse fibers. Each fixed-test
section of wrong diffuse fallback is a finite union of null cylinders. -/

open Lattice A4Borel A4CodedNull
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedDiffuseLabelFiber (X atoms embed y : bSet B) : bSet B :=
  bSet.subset.mk (u := X) (fun k => (X.func k ∈ᴮ atoms)ᶜ ⊓ (bSet.pair (X.func k) y ∈ᴮ embed))

theorem namedDiffuseLabelFiber_mem (X atoms embed y x : bSet B) :
    (x ∈ᴮ namedDiffuseLabelFiber X atoms embed y) =
      (x ∈ᴮ X) ⊓ ((x ∈ᴮ atoms)ᶜ ⊓ (bSet.pair x y ∈ᴮ embed)) :=
  comprehension_mem_value X _ (bSet.B_ext_inf (bSet.B_ext_neg (h := bSet.B_ext_mem_left))
    bSet.B_ext_pair_mem_left) x

private theorem null_of_subset {Γ : B} {N S T : bSet B} (hN : Γ ≤ sigmaIdealClosureValue N)
    (hT : Γ ≤ T ∈ᴮ N) (hSub : Γ ≤ S ⊆ᴮ T) : Γ ≤ S ∈ᴮ N :=
  (le_inf (((hN.trans inf_le_left).trans (iInf_le _ T)).trans (iInf_le _ S))
    (le_inf hT hSub)).trans bv_imp_elim

/-- The inverse of a label under the injection within the nonatomic part
has measure zero, including on conditions where the inverse is empty. -/
theorem namedDiffuseLabelFiber_null {Γ : B} {X atoms embed y nulls : bSet B}
    (hN : Γ ≤ sigmaIdealClosureValue nulls) (hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ nulls)
    (hInj : Γ ≤ bSet.is_inj embed)
    (hSingleton : Γ ≤ ⨅ x : bSet B, ((x ∈ᴮ X) ⊓ (x ∈ᴮ atoms)ᶜ) ⟹ (({x} : bSet B) ∈ᴮ nulls)) :
    Γ ≤ namedDiffuseLabelFiber X atoms embed y ∈ᴮ nulls := by
  let S := namedDiffuseLabelFiber X atoms embed y
  let e := bSet.exists_mem S
  have hs : Γ = (Γ ⊓ e) ⊔ (Γ ⊓ eᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [hs]
  apply sup_le
  · obtain ⟨x,hx⟩ := bSet.exists_convert (show Γ ⊓ e ≤ ⨆ x : bSet B, x ∈ᴮ S from inf_le_right)
      bSet.B_ext_mem_left
    rw [namedDiffuseLabelFiber_mem] at hx
    have hSingle : Γ ⊓ e ≤ ({x} : bSet B) ∈ᴮ nulls :=
      (le_inf (inf_le_left.trans (hSingleton.trans (iInf_le _ x)))
        (le_inf (hx.trans inf_le_left) (hx.trans (inf_le_right.trans inf_le_left)))).trans bv_imp_elim
    refine null_of_subset (inf_le_left.trans hN) hSingle ?_
    rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,namedDiffuseLabelFiber_mem]
    apply bSet.mem_singleton_of_eq
    exact bSet.eq_of_is_inj_of_eq (inf_le_left.trans (inf_le_left.trans hInj)) bSet.bv_refl
      (inf_le_left.trans (hx.trans (inf_le_right.trans inf_le_right)))
      (inf_le_right.trans (inf_le_right.trans inf_le_right))
  · refine null_of_subset (inf_le_left.trans hN) (inf_le_left.trans hEmpty) ?_
    rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction]
    exact ((le_inf (inf_le_right.trans (le_iSup (fun z : bSet B => z ∈ᴮ S) z)) (inf_le_left.trans inf_le_right)).trans_eq
      inf_compl_eq_bot).trans bot_le

def namedTrainingCoordinatePreimage (S A : bSet B) (j : ℕ) : bSet B :=
  bSet.subset.mk (u := S) (fun k => ⨆ x : bSet B, (x ∈ᴮ A) ⊓ (bSet.pair (bSet.of_nat j) x ∈ᴮ S.func k))

theorem namedTrainingCoordinatePreimage_mem (S A : bSet B) (j : ℕ) (s : bSet B) :
    (s ∈ᴮ namedTrainingCoordinatePreimage S A j) =
      (s ∈ᴮ S) ⊓ ⨆ x : bSet B, (x ∈ᴮ A) ⊓ (bSet.pair (bSet.of_nat j) x ∈ᴮ s) :=
  comprehension_mem_value S _ (bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_right)) s

private theorem chosenDiffuseValue_training_ext (X atoms embed y : bSet B) (n : ℕ) :
    bSet.B_ext (fun s => chosenDiffuseValue X atoms embed s y n) := by
  have hw (j : ℕ) : bSet.B_ext (fun s => diffuseCoordinateValue X atoms s j) :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_right)
  have hfirst (j : Fin n) :
      bSet.B_ext (fun s => firstLiveCoordinate (fun k => diffuseCoordinateValue X atoms s k.val) j) :=
    bSet.B_ext_inf (hw j.val) (bSet.B_ext_neg (h := bSet.B_ext_iSup (h := fun k : {k : Fin n // k < j} =>
      hw k.val.val)))
  exact bSet.B_ext_iSup (h := fun j => bSet.B_ext_inf (hfirst j) (bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_right) bSet.B_ext_const)))

/-- Training records where the diffuse branch agrees with a fixed test
label. The potentially agreeing default on the atomic branch is excluded. -/
def namedDiffuseFailureTraining (S X atoms embed y : bSet B) (n : ℕ) : bSet B :=
  bSet.subset.mk (u := S) (fun k => chosenDiffuseValue X atoms embed (S.func k) y n)

theorem namedDiffuseFailureTraining_mem (S X atoms embed y : bSet B) (n : ℕ) (s : bSet B) :
    (s ∈ᴮ namedDiffuseFailureTraining S X atoms embed y n) =
      (s ∈ᴮ S) ⊓ chosenDiffuseValue X atoms embed s y n :=
  comprehension_mem_value S _ (chosenDiffuseValue_training_ext X atoms embed y n) s

/-- For a fixed test label, the fallback-agreement section is null under
training whenever the training law's coordinate marginals preserve null
sets of the input law. This proof uses the genuine finite tuple lookup. -/
theorem namedDiffuseFailureTraining_null {Γ : B} {S X atoms embed y inputNull trainNull : bSet B} (n : ℕ)
    (hInput : Γ ≤ sigmaIdealClosureValue inputNull) (hTrain : Γ ≤ sigmaIdealClosureValue trainNull)
    (hInputEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ inputNull) (hTrainEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ trainNull)
    (hInj : Γ ≤ bSet.is_inj embed)
    (hSingleton : Γ ≤ ⨅ x : bSet B, ((x ∈ᴮ X) ⊓ (x ∈ᴮ atoms)ᶜ) ⟹ (({x} : bSet B) ∈ᴮ inputNull))
    (hMarginal : ∀ j : Fin n, Γ ≤ ⨅ C : bSet B, (C ∈ᴮ inputNull) ⟹
      (namedTrainingCoordinatePreimage S C j.val ∈ᴮ trainNull)) :
    Γ ≤ namedDiffuseFailureTraining S X atoms embed y n ∈ᴮ trainNull := by
  let C := namedDiffuseLabelFiber X atoms embed y
  let F (j : ℕ) := if j < n then namedTrainingCoordinatePreimage S C j else (∅ : bSet B)
  have hC : Γ ≤ C ∈ᴮ inputNull := namedDiffuseLabelFiber_null hInput hInputEmpty hInj hSingleton
  have hF (j : ℕ) : Γ ≤ F j ∈ᴮ trainNull := by
    by_cases hj : j < n
    · rw [show F j = namedTrainingCoordinatePreimage S C j from if_pos hj]
      exact (le_inf ((hMarginal ⟨j,hj⟩).trans (iInf_le _ C)) hC).trans bv_imp_elim
    · rw [show F j = ∅ from if_neg hj]
      exact hTrainEmpty
  refine null_of_subset hTrain (namedIndexedUnion_null F hTrain hF) ?_
  rw [bSet.subset_unfold']
  apply le_iInf
  intro s
  rw [← deduction,namedDiffuseFailureTraining_mem,namedIndexedUnion_mem]
  unfold chosenDiffuseValue
  simp only [inf_iSup_eq']
  apply iSup_le
  intro j
  apply iSup_le
  intro x
  apply le_iSup_of_le j.val
  rw [show F j.val = namedTrainingCoordinatePreimage S C j.val from if_pos j.isLt,namedTrainingCoordinatePreimage_mem]
  apply le_inf (inf_le_right.trans inf_le_left)
  apply le_iSup_of_le x
  change _ ≤ (x ∈ᴮ namedDiffuseLabelFiber X atoms embed y) ⊓ (bSet.pair (bSet.of_nat j.val) x ∈ᴮ s)
  rw [namedDiffuseLabelFiber_mem]
  exact le_inf (le_inf
    (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))))
    (le_inf (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))))
      (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))))
    (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))))

/-- On the diffuse branch, a fallback agreed with the test label exactly
when the training record belongs to the named null section. -/
theorem namedDiffuseFailureTraining_lookup {Γ : B} {S X atoms embed default s y : bSet B} (n : ℕ)
    (hs : Γ ≤ s ∈ᴮ S) (hLive : Γ ≤ diffuseTrainingValue X atoms s n)
    (hMatch : Γ ≤ diffuseFallbackValue X atoms embed default s y n) :
    Γ ≤ s ∈ᴮ namedDiffuseFailureTraining S X atoms embed y n := by
  rw [namedDiffuseFailureTraining_mem]
  apply le_inf hs
  refine (le_inf hLive hMatch).trans ?_
  unfold diffuseFallbackValue
  rw [inf_sup_left,← inf_assoc,inf_compl_eq_bot,bot_inf_eq,sup_bot_eq]
  exact inf_le_right

#print axioms namedDiffuseLabelFiber_null
#print axioms namedDiffuseFailureTraining_null
#print axioms namedDiffuseFailureTraining_lookup

end A4CH

