import A4CHAtomicEssentialUnion

/-! The first selected test gives an actual deterministic label on a
fixed atomic training fiber. Its missed high-score tests are null. -/

open Lattice A4Borel A4CodedNull
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def restrictAtomicTests (X U J R : bSet B) : bSet B :=
  namedPairRelation U X (fun i x => (i ∈ᴮ J) ⊓ (bSet.pair i x ∈ᴮ R))

private theorem restrictAtomicTests_pair (X U J R j x : bSet B) :
    (bSet.pair j x ∈ᴮ restrictAtomicTests X U J R) =
      ((j ∈ᴮ U) ⊓ (x ∈ᴮ X)) ⊓ ((j ∈ᴮ J) ⊓ (bSet.pair j x ∈ᴮ R)) :=
  namedPairRelation_mem U X _ (fun _ => bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_left)
    (fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right) j x

def namedSelectedAtomicTest (X U J R : bSet B) : bSet B :=
  namedEarliestTestGraph X U (restrictAtomicTests X U J R)

private theorem selectedAtomicTest_ex {Γ : B} {X U J R x : bSet B}
    (hOrd : Γ ≤ bSet.Ord U) (hSub : Γ ≤ J ⊆ᴮ U)
    (hx : Γ ≤ x ∈ᴮ namedBadUnion X J R) :
    Γ ≤ ⨆ j : bSet B, bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R := by
  rw [namedBadUnion_mem] at hx
  let P (j : bSet B) := bSet.pair j x ∈ᴮ restrictAtomicTests X U J R
  have hEx : Γ ≤ ⨆ j : bSet B, (j ∈ᴮ U) ⊓ P j := by
    have hX := hx.trans inf_le_left
    refine (le_inf le_rfl (hx.trans inf_le_right)).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro j
    apply le_iSup_of_le j
    have hU : Γ ⊓ ((j ∈ᴮ J) ⊓ (bSet.pair j x ∈ᴮ R)) ≤ j ∈ᴮ U :=
      bSet.mem_of_mem_subset (inf_le_left.trans hSub) (inf_le_right.trans inf_le_left)
    change _ ≤ (j ∈ᴮ U) ⊓ (bSet.pair j x ∈ᴮ restrictAtomicTests X U J R)
    rw [restrictAtomicTests_pair]
    exact le_inf hU (le_inf (le_inf hU (inf_le_left.trans hX)) inf_le_right)
  refine (le_inf (hx.trans inf_le_left)
    (earliestValue_exists P bSet.B_ext_pair_mem_left (hOrd.trans (inf_le_left.trans inf_le_right)) hEx)).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro j
  apply le_iSup_of_le j
  rw [namedSelectedAtomicTest,namedEarliestTestGraph_pair]
  exact le_inf (le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_left))) inf_le_right

private theorem selectedAtomicTest_value {Γ : B} {X U J R x j : bSet B}
    (hj : Γ ≤ bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R) :
    Γ ≤ ((j ∈ᴮ U) ⊓ (j ∈ᴮ J)) ⊓ (bSet.pair j x ∈ᴮ R) := by
  rw [namedSelectedAtomicTest,namedEarliestTestGraph_pair] at hj
  have hR : Γ ≤ bSet.pair j x ∈ᴮ restrictAtomicTests X U J R := 
    hj.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
  rw [restrictAtomicTests_pair] at hR
  exact le_inf (le_inf (hj.trans (inf_le_left.trans inf_le_right)) (hR.trans (inf_le_right.trans inf_le_left)))
    (hR.trans (inf_le_right.trans inf_le_right))

private def atomicSelectedPrediction (X U J R L default x y : bSet B) : B :=
  (⨆ j : bSet B, (bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R) ⊓
      (bSet.pair (bSet.pair j x) y ∈ᴮ L)) ⊔
    ((x ∈ᴮ namedBadUnion X J R)ᶜ ⊓ (y =ᴮ default))

def namedAtomicSelectedPredictor (X U J Y R L default : bSet B) : bSet B :=
  namedPairRelation X Y (atomicSelectedPrediction X U J R L default)

theorem namedAtomicSelectedPredictor_pair (X U J Y R L default x y : bSet B) :
    (bSet.pair x y ∈ᴮ namedAtomicSelectedPredictor X U J Y R L default) =
      ((x ∈ᴮ X) ⊓ (y ∈ᴮ Y)) ⊓ atomicSelectedPrediction X U J R L default x y := by
  unfold namedAtomicSelectedPredictor
  apply namedPairRelation_mem
  · intro z
    unfold atomicSelectedPrediction
    refine bSet.B_ext_sup (h₁ := ?_) (h₂ := ?_)
    · apply bSet.B_ext_iSup
      intro j
      apply bSet.B_ext_inf bSet.B_ext_pair_mem_left
      exact bSet.B_ext_term (fun p => bSet.pair p z ∈ᴮ L) (fun x => bSet.pair j x)
        bSet.B_ext_pair_mem_left (fun h => bSet.pair_congr bSet.bv_refl h)
    · exact bSet.B_ext_inf (bSet.B_ext_neg (h := bSet.B_ext_mem_left)) bSet.B_ext_const
  · intro w
    unfold atomicSelectedPrediction
    refine bSet.B_ext_sup (h₁ := ?_) (h₂ := ?_)
    · exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)
    · exact bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left

/-- Restrict pairwise disagreements to tests on which both indexed
targets demand their high-score label. -/
def namedAtomicCompatibilityError (X U R L i : bSet B) : bSet B :=
  namedPairRelation U X (fun j x =>
    ((bSet.pair i x ∈ᴮ R) ⊓ (bSet.pair j x ∈ᴮ R)) ⊓
      ⨆ y : bSet B, ⨆ z : bSet B, ((bSet.pair (bSet.pair i x) y ∈ᴮ L) ⊓
        (bSet.pair (bSet.pair j x) z ∈ᴮ L)) ⊓ (y =ᴮ z)ᶜ)

theorem namedAtomicCompatibilityError_pair (X U R L i j x : bSet B) :
    (bSet.pair j x ∈ᴮ namedAtomicCompatibilityError X U R L i) =
      ((j ∈ᴮ U) ⊓ (x ∈ᴮ X)) ⊓ (((bSet.pair i x ∈ᴮ R) ⊓ (bSet.pair j x ∈ᴮ R)) ⊓
        ⨆ y : bSet B, ⨆ z : bSet B, ((bSet.pair (bSet.pair i x) y ∈ᴮ L) ⊓
          (bSet.pair (bSet.pair j x) z ∈ᴮ L)) ⊓ (y =ᴮ z)ᶜ) := by
  have hL (j y : bSet B) : bSet.B_ext (fun x => bSet.pair (bSet.pair j x) y ∈ᴮ L) :=
    bSet.B_ext_term (fun p => bSet.pair p y ∈ᴮ L) (fun x => bSet.pair j x)
      bSet.B_ext_pair_mem_left (fun h => bSet.pair_congr bSet.bv_refl h)
  exact namedPairRelation_mem U X _
    (fun x => bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_left)
      (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
        bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const (labelGraph_index_ext L x _)) bSet.B_ext_const))))
    (fun j => bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_pair_mem_right bSet.B_ext_pair_mem_right)
      (bSet.B_ext_iSup (h := fun y => bSet.B_ext_iSup (h := fun z =>
        bSet.B_ext_inf (bSet.B_ext_inf (hL i y) (hL j z)) bSet.B_ext_const)))) j x

private theorem atomicSelectedPredictor_agrees {Γ : B} {X U J Y R L default i x y : bSet B}
    (hOrd : Γ ≤ bSet.Ord U) (hSub : Γ ≤ J ⊆ᴮ U) (hLabel : Γ ≤ bSet.is_func' (bSet.prod U X) Y L)
    (hx : Γ ≤ x ∈ᴮ X) (hy : Γ ≤ y ∈ᴮ Y)
    (hTest : Γ ≤ bSet.pair i x ∈ᴮ R) (hTrue : Γ ≤ bSet.pair (bSet.pair i x) y ∈ᴮ L)
    (hIn : Γ ≤ x ∈ᴮ namedBadUnion X J R)
    (hOff : Γ ≤ (x ∈ᴮ namedBadUnion X J (namedAtomicCompatibilityError X U R L i))ᶜ) :
    Γ ≤ bSet.pair x y ∈ᴮ namedAtomicSelectedPredictor X U J Y R L default := by
  rw [namedAtomicSelectedPredictor_pair]
  apply le_inf (le_inf hx hy)
  refine (le_inf le_rfl (selectedAtomicTest_ex hOrd hSub hIn)).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro j
  let Δ := Γ ⊓ (bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R)
  have hΓ : Δ ≤ Γ := inf_le_left
  have hj := selectedAtomicTest_value (show Δ ≤ bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R from inf_le_right)
  have hPair : Δ ≤ bSet.pair j x ∈ᴮ bSet.prod U X :=
    bSet.prod_mem (hj.trans (inf_le_left.trans inf_le_left)) (hΓ.trans hx)
  have hLab : Δ ≤ ⨆ z : bSet B, (z ∈ᴮ Y) ⊓ (bSet.pair (bSet.pair j x) z ∈ᴮ L) :=
    (le_inf (hΓ.trans ((hLabel.trans inf_le_right).trans (iInf_le _ (bSet.pair j x)))) hPair).trans bv_imp_elim
  refine (le_inf le_rfl hLab).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro z
  let Θ := Δ ⊓ ((z ∈ᴮ Y) ⊓ (bSet.pair (bSet.pair j x) z ∈ᴮ L))
  have hEq : Θ ≤ y =ᴮ z := by
    rw [← compl_compl (y =ᴮ z)]
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    let Ξ := Θ ⊓ (y =ᴮ z)ᶜ
    have hΔ : Ξ ≤ Δ := inf_le_left.trans inf_le_left
    have hBad : Ξ ≤ bSet.pair j x ∈ᴮ namedAtomicCompatibilityError X U R L i := by
      rw [namedAtomicCompatibilityError_pair]
      exact le_inf (le_inf (hΔ.trans (hj.trans (inf_le_left.trans inf_le_left))) (hΔ.trans (hΓ.trans hx)))
        (le_inf (le_inf (hΔ.trans (hΓ.trans hTest)) (hΔ.trans (hj.trans inf_le_right)))
          (le_iSup_of_le y (le_iSup_of_le z (le_inf
            (le_inf (hΔ.trans (hΓ.trans hTrue)) (inf_le_left.trans (inf_le_right.trans inf_le_right))) inf_le_right))))
    have hErr : Ξ ≤ x ∈ᴮ namedBadUnion X J (namedAtomicCompatibilityError X U R L i) := by
      rw [namedBadUnion_mem]
      exact le_inf (hΔ.trans (hΓ.trans hx)) (le_iSup_of_le j
        (le_inf (hΔ.trans (hj.trans (inf_le_left.trans inf_le_right))) hBad))
    exact (le_inf hErr (hΔ.trans (hΓ.trans hOff))).trans_eq inf_compl_eq_bot
  have hOut : Θ ≤ bSet.pair (bSet.pair j x) y ∈ᴮ L :=
    (le_inf (bSet.bv_symm hEq) (inf_le_right.trans inf_le_right)).trans (bSet.B_ext_pair_mem_right z y)
  exact (le_iSup_of_le j (le_inf (inf_le_left.trans inf_le_right) hOut)).trans le_sup_left

def namedAtomicHighScoreMiss (X U J Y R L default i : bSet B) : bSet B :=
  bSet.subset.mk (u := X) (fun k =>
    let x := X.func k
    (bSet.pair i x ∈ᴮ R) ⊓ ⨆ y : bSet B, ((y ∈ᴮ Y) ⊓ (bSet.pair (bSet.pair i x) y ∈ᴮ L)) ⊓
      (bSet.pair x y ∈ᴮ namedAtomicSelectedPredictor X U J Y R L default)ᶜ)

private theorem namedAtomicHighScoreMiss_mem (X U J Y R L default i x : bSet B) :
    (x ∈ᴮ namedAtomicHighScoreMiss X U J Y R L default i) = (x ∈ᴮ X) ⊓
      ((bSet.pair i x ∈ᴮ R) ⊓ ⨆ y : bSet B, ((y ∈ᴮ Y) ⊓ (bSet.pair (bSet.pair i x) y ∈ᴮ L)) ⊓
        (bSet.pair x y ∈ᴮ namedAtomicSelectedPredictor X U J Y R L default)ᶜ) :=
  comprehension_mem_value X _ (bSet.B_ext_inf bSet.B_ext_pair_mem_right
    (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const
      (bSet.B_ext_term (fun p => bSet.pair p y ∈ᴮ L) (fun x => bSet.pair i x) bSet.B_ext_pair_mem_left
        (fun h => bSet.pair_congr bSet.bv_refl h))) (bSet.B_ext_neg (h := bSet.B_ext_pair_mem_left))))) x

/-- For a fixed atomic training fiber, the first selected test's actual
prediction only misses a high-score label on a named test-null set.
The two reasons are failure of essential coverage and a conflict with
one of the internally countably many selected tests. -/
theorem omegaOne_atomicSelectedPredictor_highScore_miss_null {Γ : B} {X Y R L default N i : bSet B}
    (hN : Γ ≤ sigmaIdealClosureValue N) (hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ N)
    (hi : Γ ≤ i ∈ᴮ omegaOne)
    (hCount : Γ ≤ bSet.injects_into (namedEssentialTestIndices X omegaOne R N) bSet.omega)
    (hL : Γ ≤ bSet.is_func' (bSet.prod omegaOne X) Y L)
    (hPair : Γ ≤ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedRelationSection X (namedAtomicCompatibilityError X omegaOne R L i) j ∈ᴮ N)) :
    Γ ≤ namedAtomicHighScoreMiss X omegaOne (namedEssentialTestIndices X omegaOne R N) Y R L default i ∈ᴮ N := by
  let U : bSet B := omegaOne
  let J := namedEssentialTestIndices X U R N
  let Q := namedAtomicCompatibilityError X U R L i
  let E := namedBadUnion X J Q
  let M := namedUncoveredTest X U R N i
  have hSub : Γ ≤ J ⊆ᴮ U := bSet.subset.mk_subset
  have hE : Γ ≤ E ∈ᴮ N := by
    apply namedBadUnion_null hN hEmpty hCount
    apply le_iInf
    intro j
    rw [← deduction]
    apply le_iSup_of_le (namedRelationSection X Q j)
    refine le_inf ((le_inf (inf_le_left.trans (hPair.trans (iInf_le _ j)))
      (bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right)).trans bv_imp_elim) ?_
    apply le_iInf
    intro x
    rw [namedRelationSection_mem]
    exact le_top.trans (ba_imp_self).ge
  have hM : Γ ≤ M ∈ᴮ N := omegaOne_namedUncoveredTest_null hN hEmpty hi
  let F (n : ℕ) := if n = 0 then E else M
  have hF (n : ℕ) : Γ ≤ F n ∈ᴮ N := by by_cases hn : n = 0 <;> simp [F,hn,hE,hM]
  have hUnion := namedIndexedUnion_null F hN hF
  let A := namedAtomicHighScoreMiss X U J Y R L default i
  apply (le_inf (((hN.trans inf_le_left).trans (iInf_le _ (namedIndexedUnion F))).trans (iInf_le _ A))
    (le_inf hUnion ?_)).trans bv_imp_elim
  rw [bSet.subset_unfold']
  apply le_iInf
  intro x
  rw [← deduction,namedAtomicHighScoreMiss_mem,namedIndexedUnion_mem]
  change Γ ⊓ ((x ∈ᴮ X) ⊓ ((bSet.pair i x ∈ᴮ R) ⊓ ⨆ y : bSet B,
    ((y ∈ᴮ Y) ⊓ (bSet.pair (bSet.pair i x) y ∈ᴮ L)) ⊓
      (bSet.pair x y ∈ᴮ namedAtomicSelectedPredictor X U J Y R L default)ᶜ)) ≤ _
  simp only [inf_iSup_eq']
  apply iSup_le
  intro y
  let Δ := Γ ⊓ ((x ∈ᴮ X) ⊓ ((bSet.pair i x ∈ᴮ R) ⊓ (((y ∈ᴮ Y) ⊓
    (bSet.pair (bSet.pair i x) y ∈ᴮ L)) ⊓
      (bSet.pair x y ∈ᴮ namedAtomicSelectedPredictor X U J Y R L default)ᶜ)))
  let V := x ∈ᴮ namedBadUnion X J R
  have hPart : Δ = (Δ ⊓ V) ⊔ (Δ ⊓ Vᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  change Δ ≤ _
  rw [hPart]
  apply sup_le
  · apply le_iSup_of_le 0
    change _ ≤ x ∈ᴮ F 0
    rw [show F 0 = E from if_pos rfl]
    rw [← compl_compl (x ∈ᴮ E)]
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    let Ξ := (Δ ⊓ V) ⊓ (x ∈ᴮ E)ᶜ
    have hΔ : Ξ ≤ Δ := inf_le_left.trans inf_le_left
    have hx : Ξ ≤ x ∈ᴮ X := hΔ.trans (inf_le_right.trans inf_le_left)
    have hR : Ξ ≤ bSet.pair i x ∈ᴮ R := hΔ.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
    have hy : Ξ ≤ y ∈ᴮ Y := hΔ.trans (inf_le_right.trans (inf_le_right.trans
      (inf_le_right.trans (inf_le_left.trans inf_le_left))))
    have hTrue : Ξ ≤ bSet.pair (bSet.pair i x) y ∈ᴮ L := hΔ.trans (inf_le_right.trans (inf_le_right.trans
      (inf_le_right.trans (inf_le_left.trans inf_le_right))))
    have hΓ : Ξ ≤ Γ := hΔ.trans inf_le_left
    have hOut := atomicSelectedPredictor_agrees (default := default) (hΓ.trans (bSet.check_Ord PSet.aleph_one_Ord))
      (hΓ.trans hSub) (hΓ.trans hL) hx hy hR hTrue (inf_le_left.trans inf_le_right) inf_le_right
    exact (le_inf hOut (hΔ.trans (inf_le_right.trans (inf_le_right.trans
      (inf_le_right.trans inf_le_right))))).trans_eq inf_compl_eq_bot
  · apply le_iSup_of_le 1
    change _ ≤ x ∈ᴮ F 1
    rw [show F 1 = M from if_neg (by decide),namedUncoveredTest_mem]
    exact le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
      (le_inf (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))) inf_le_right)

#print axioms omegaOne_atomicSelectedPredictor_highScore_miss_null

end A4CH


