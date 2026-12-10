import A4CHCountablePackingNames

/-! Finiteness of the named probability law bounds the number of
disjoint fibers above each positive checked threshold. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedDisjointValue (A C : bSet B) : B :=
  ⨅ z : bSet B, ((z ∈ᴮ A) ⊓ (z ∈ᴮ C)) ⟹ (⊥ : B)

def namedUnion₂ (A C : bSet B) : bSet B :=
  namedIndexedUnion (fun j : Bool => if j then C else A)

theorem namedUnion₂_mem (A C z : bSet B) :
    (z ∈ᴮ namedUnion₂ A C) = (z ∈ᴮ A) ⊔ (z ∈ᴮ C) := by
  rw [namedUnion₂,namedIndexedUnion_mem,iSup_bool_eq]
  simp [sup_comm]

/-- The probability lower cut of a disjoint union dominates the
sum of two checked lower cuts. This is the finite-additivity port. -/
def namedStrictMeasureAdditive (gt : bSet B → ℚ → B) : B :=
  ⨅ (A : bSet B) (C : bSet B) (r : ℚ) (s : ℚ),
    ((gt A r ⊓ gt C s) ⊓ namedDisjointValue A C) ⟹ gt (namedUnion₂ A C) (r+s)

/-- A checked strict lower cut at one or more cannot hold on a subset
of the probability space. -/
def namedStrictMeasureBounded (X : bSet B) (gt : bSet B → ℚ → B) : B :=
  ⨅ (A : bSet B) (r : {s : ℚ // 1 ≤ s}), (A ⊆ᴮ X) ⟹ (gt A r.val)ᶜ

private theorem labelFibers_disjoint {Γ : B} {X lab y z : bSet B}
    (hFunc : Γ ≤ bSet.is_func lab) (hNe : Γ ≤ (y =ᴮ z)ᶜ) :
    Γ ≤ namedDisjointValue (namedLabelFiber X lab y) (namedLabelFiber X lab z) := by
  apply le_iInf
  intro x
  rw [← deduction,namedLabelFiber_mem,namedLabelFiber_mem]
  let Δ := Γ ⊓ (((x ∈ᴮ X) ⊓ (bSet.pair x y ∈ᴮ lab)) ⊓ ((x ∈ᴮ X) ⊓ (bSet.pair x z ∈ᴮ lab)))
  have he : Δ ≤ y =ᴮ z := bSet.eq_of_is_func_of_eq (inf_le_left.trans hFunc) bSet.bv_refl
    (inf_le_right.trans (inf_le_left.trans inf_le_right))
    (inf_le_right.trans (inf_le_right.trans inf_le_right))
  exact (le_inf he (inf_le_left.trans hNe)).trans_eq inf_compl_eq_bot

private theorem exists_namedFiniteUnion_measGreater {Γ : B} {gt : bSet B → ℚ → B}
    (hAdd : Γ ≤ namedStrictMeasureAdditive gt) (r : ℚ) (n : ℕ)
    (F : Fin (n+1) → bSet B) (hGT : ∀ i, Γ ≤ gt (F i) r)
    (hDisj : ∀ i j, i ≠ j → Γ ≤ namedDisjointValue (F i) (F j)) :
    ∃ U : bSet B, (∀ z : bSet B, (z ∈ᴮ U) = ⨆ i : Fin (n+1), z ∈ᴮ F i) ∧
      Γ ≤ gt U (((n+1 : ℕ) : ℚ)*r) := by
  induction n with
  | zero =>
    refine ⟨F 0,?_,?_⟩
    · intro z
      exact le_antisymm (le_iSup (fun i : Fin (0+1) => z ∈ᴮ F i) 0) (iSup_le fun i => by have hi : i = 0 := Fin.ext (by omega); subst i; exact le_rfl)
    · simpa only [Nat.zero_add,Nat.cast_one,one_mul] using hGT 0
  | succ n ih =>
    let G (i : Fin (n+1)) := F i.succ
    obtain ⟨U,hU,hGU⟩ := ih G (fun j => hGT _) (fun j k hj => hDisj _ _ (fun he => hj (Fin.succ_injective _ he)))
    refine ⟨namedUnion₂ (F 0) U,?_,?_⟩
    · intro z
      rw [namedUnion₂_mem,hU]
      apply le_antisymm
      · exact sup_le (le_iSup (fun i : Fin (n+1+1) => z ∈ᴮ F i) 0) (iSup_le fun j => le_iSup (fun i : Fin (n+1+1) => z ∈ᴮ F i) j.succ)
      · apply iSup_le
        intro i
        refine Fin.cases le_sup_left (fun j => ?_) i
        exact (le_iSup (fun j : Fin (n+1) => z ∈ᴮ G j) j).trans le_sup_right
    · have hd : Γ ≤ namedDisjointValue (F 0) U := by
        apply le_iInf
        intro z
        rw [← deduction,hU,inf_iSup_eq',inf_iSup_eq']
        apply iSup_le
        intro j
        have hj : Γ ≤ namedDisjointValue (F 0) (F j.succ) := hDisj 0 j.succ (Ne.symm (Fin.succ_ne_zero _))
        exact (le_inf (inf_le_left.trans (hj.trans (iInf_le _ z))) inf_le_right).trans bv_imp_elim
      have hsum : r + (((n+1 : ℕ):ℚ)*r) = (((n+1+1 : ℕ):ℚ)*r) := by
        push_cast
        ring
      rw [← hsum]
      have hh := (((hAdd.trans (iInf_le _ (F 0))).trans (iInf_le _ U)).trans (iInf_le _ r)).trans
        (iInf_le _ (((n+1 : ℕ):ℚ)*r))
      exact (le_inf hh (le_inf (le_inf (hGT 0) hGU) hd)).trans bv_imp_elim

private def namedMeasuredLabelLayer (X Y lab : bSet B) (gt : bSet B → ℚ → B) (r : ℚ) : bSet B :=
  bSet.subset.mk (u := Y) (fun k => gt (namedLabelFiber X lab (Y.func k)) r)

private theorem namedMeasuredLabelLayer_mem (X Y lab : bSet B) (gt : bSet B → ℚ → B) (r : ℚ)
    (hExt : bSet.B_ext (fun y => gt (namedLabelFiber X lab y) r)) (y : bSet B) :
    (y ∈ᴮ namedMeasuredLabelLayer X Y lab gt r) = (y ∈ᴮ Y) ⊓ gt (namedLabelFiber X lab y) r :=
  comprehension_mem_value Y _ hExt y

def labelFiberThreshold (k : ℕ) : ℚ := 1 / ((k+1 : ℕ) : ℚ)

/-- The threshold layer greater than 1/(k+1) has at most k labels.
The bound is obtained from the actual disjointness of graph fibers. -/
theorem namedMeasuredLabelLayer_packing {Γ : B} {X Y lab : bSet B} {gt : bSet B → ℚ → B} (k : ℕ)
    (hFunc : Γ ≤ bSet.is_func lab) (hAdd : Γ ≤ namedStrictMeasureAdditive gt)
    (hBound : Γ ≤ namedStrictMeasureBounded X gt)
    (hExt : bSet.B_ext (fun y => gt (namedLabelFiber X lab y) (labelFiberThreshold k))) :
    Γ ≤ namedPackingSizeBound (namedMeasuredLabelLayer X Y lab gt (labelFiberThreshold k)) k := by
  let r := labelFiberThreshold k
  let A := namedMeasuredLabelLayer X Y lab gt r
  apply le_iInf
  intro F
  rw [← deduction]
  let Δ := Γ ⊓ ((⨅ i : Fin (k+1), F i ∈ᴮ A) ⊓
    ⨅ i : Fin (k+1), ⨅ j : Fin (k+1), ⨅ _ : i ≠ j, (F i =ᴮ F j)ᶜ)
  let E (i : Fin (k+1)) := namedLabelFiber X lab (F i)
  have hGT (i : Fin (k+1)) : Δ ≤ gt (E i) r :=
    ((inf_le_right.trans (inf_le_left.trans (iInf_le _ i))).trans_eq
      (namedMeasuredLabelLayer_mem X Y lab gt r hExt (F i))).trans inf_le_right
  have hDis (i j : Fin (k+1)) (hne : i ≠ j) : Δ ≤ namedDisjointValue (E i) (E j) :=
    labelFibers_disjoint (inf_le_left.trans hFunc) (inf_le_right.trans (inf_le_right.trans
      (((iInf_le (fun i => ⨅ j, ⨅ _ : i ≠ j, (F i =ᴮ F j)ᶜ) i).trans (iInf_le _ j)).trans (iInf_le _ hne))))
  obtain ⟨U,hU,hGU⟩ := exists_namedFiniteUnion_measGreater (inf_le_left.trans hAdd) r k E hGT hDis
  have hSub : Δ ≤ U ⊆ᴮ X := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,hU,inf_iSup_eq']
    apply iSup_le
    intro i
    exact inf_le_right.trans ((namedLabelFiber_mem X lab (F i) z).le.trans inf_le_left)
  have hOne : (((k+1 : ℕ):ℚ)*r) = 1 := by
    have hPos : (0 : ℚ) < ((k+1 : ℕ) : ℚ) := by positivity
    dsimp [r,labelFiberThreshold]
    field_simp
  rw [hOne] at hGU
  have hAt : Δ ≤ (U ⊆ᴮ X) ⟹ (gt U 1)ᶜ :=
    (inf_le_left.trans (hBound.trans (iInf_le _ U))).trans (iInf_le _ (⟨1,le_rfl⟩ : {s : ℚ // 1 ≤ s}))
  exact (le_inf hGU ((le_inf hAt hSub).trans bv_imp_elim)).trans_eq inf_compl_eq_bot

/-- Internal countability of the positive atoms follows from finite
additivity, boundedness and rational approximation of positive mass. -/
theorem namedNonnullLabels_countable {Γ : B} {X Y lab testNull : bSet B} {gt : bSet B → ℚ → B}
    (hFunc : Γ ≤ bSet.is_func lab) (hAdd : Γ ≤ namedStrictMeasureAdditive gt)
    (hBound : Γ ≤ namedStrictMeasureBounded X gt)
    (hExt : ∀ r, bSet.B_ext (fun y => gt (namedLabelFiber X lab y) r))
    (hApprox : Γ ≤ ⨅ y : bSet B, (y ∈ᴮ Y) ⟹
      ((namedLabelFiber X lab y ∈ᴮ testNull)ᶜ ⟹ ⨆ k : ℕ, gt (namedLabelFiber X lab y) (labelFiberThreshold k))) :
    Γ ≤ bSet.injects_into (namedNonnullLabels X Y lab testNull) bSet.omega := by
  let L (k : ℕ) := namedMeasuredLabelLayer X Y lab gt (labelFiberThreshold k)
  apply injects_into_omega_of_countable_finite_packing L id
    (fun k => namedMeasuredLabelLayer_packing k hFunc hAdd hBound (hExt _))
  apply le_iInf
  intro y
  rw [← deduction,namedNonnullLabels_mem]
  let Δ := Γ ⊓ ((y ∈ᴮ Y) ⊓ (namedLabelFiber X lab y ∈ᴮ testNull)ᶜ)
  have hY : Δ ≤ y ∈ᴮ Y := inf_le_right.trans inf_le_left
  have hAvail : Δ ≤ ⨆ k : ℕ, gt (namedLabelFiber X lab y) (labelFiberThreshold k) :=
    (le_inf ((le_inf (inf_le_left.trans (hApprox.trans (iInf_le _ y))) hY).trans bv_imp_elim)
      (inf_le_right.trans inf_le_right)).trans bv_imp_elim
  refine (le_inf le_rfl hAvail).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro k
  apply le_iSup_of_le k
  rw [show (y ∈ᴮ L k) = (y ∈ᴮ Y) ⊓ gt (namedLabelFiber X lab y) (labelFiberThreshold k) from
    namedMeasuredLabelLayer_mem X Y lab gt _ (hExt _) y]
  exact le_inf (inf_le_left.trans hY) inf_le_right

/-- Evaluate the strict rational lower cut of an internal probability
graph. Rational tags are natural encodings just as in the risk ports. -/
def namedProbabilityAbove (measure reals A : bSet B) (r : ℚ) : B :=
  ⨆ p : bSet B, ((p ∈ᴮ reals) ⊓ (bSet.pair A p ∈ᴮ measure)) ⊓
    (bSet.of_nat (Encodable.encode r) ∈ᴮ p)

private theorem namedProbabilityAbove_ext (measure reals : bSet B) (r : ℚ) :
    bSet.B_ext (fun A => namedProbabilityAbove measure reals A r) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf
    (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_left) bSet.B_ext_const)

private theorem namedProbabilityAbove_fiber_ext (X lab measure reals : bSet B) (r : ℚ) :
    bSet.B_ext (fun y => namedProbabilityAbove measure reals (namedLabelFiber X lab y) r) := by
  have hFiber {Γ : B} {y z : bSet B} (hy : Γ ≤ y =ᴮ z) :
      Γ ≤ namedLabelFiber X lab y =ᴮ namedLabelFiber X lab z := by
    have step (y z : bSet B) (h : Γ ≤ y =ᴮ z) : Γ ≤ namedLabelFiber X lab y ⊆ᴮ namedLabelFiber X lab z := by
      rw [bSet.subset_unfold']
      apply le_iInf
      intro x
      rw [← deduction,namedLabelFiber_mem,namedLabelFiber_mem]
      exact le_inf (inf_le_right.trans inf_le_left)
        ((le_inf (inf_le_left.trans h) (inf_le_right.trans inf_le_right)).trans (bSet.B_ext_pair_mem_right y z))
    exact bSet.subset_ext (step y z hy) (step z y (bSet.bv_symm hy))
  exact bSet.B_ext_term (fun A => namedProbabilityAbove measure reals A r) (namedLabelFiber X lab)
    (namedProbabilityAbove_ext measure reals r) hFiber

/-- Countability of the positive label atoms for an actual named
probability evaluation graph, from its elementary rational cut laws. -/
theorem namedProbabilityAtoms_countable {Γ : B} {X Y lab measure reals testNull : bSet B}
    (hFunc : Γ ≤ bSet.is_func lab)
    (hAdd : Γ ≤ namedStrictMeasureAdditive (namedProbabilityAbove measure reals))
    (hBound : Γ ≤ namedStrictMeasureBounded X (namedProbabilityAbove measure reals))
    (hApprox : Γ ≤ ⨅ A : bSet B, (A ⊆ᴮ X) ⟹
      ((A ∈ᴮ testNull)ᶜ ⟹ ⨆ k : ℕ, namedProbabilityAbove measure reals A (labelFiberThreshold k))) :
    Γ ≤ bSet.injects_into (namedNonnullLabels X Y lab testNull) bSet.omega := by
  apply namedNonnullLabels_countable hFunc hAdd hBound (namedProbabilityAbove_fiber_ext X lab measure reals)
  apply le_iInf
  intro y
  rw [← deduction]
  have hs : Γ ⊓ (y ∈ᴮ Y) ≤ namedLabelFiber X lab y ⊆ᴮ X := bSet.subset.mk_subset
  exact (le_inf (inf_le_left.trans (hApprox.trans (iInf_le _ (namedLabelFiber X lab y)))) hs).trans bv_imp_elim

#print axioms namedProbabilityAtoms_countable

#print axioms namedMeasuredLabelLayer_packing
#print axioms namedNonnullLabels_countable

end A4CH


