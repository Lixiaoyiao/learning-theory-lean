import A4NamedRationalCoverGraphs

/-! Assemble named rational endpoint arrays into their internal function graph. -/

open LeanPapers.DirectSums.Risk Lattice
open scoped bSet Flypitch ENNReal

noncomputable section
namespace A4RationalCovers

private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := bSet (Algebra I)
private abbrev Slot := ℕ × ℕ × Bool

private def endpointSlot {I : Type} (i : Slot) : Name I :=
  bSet.pair (bSet.of_nat i.1) (bSet.pair (bSet.of_nat i.2.1) (bSet.of_nat i.2.2.toNat))

private theorem boolToNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

private theorem endpointSlot_neq {I : Type} {i j : Slot} (h : i ≠ j) :
    ((endpointSlot i : Name I) =ᴮ endpointSlot j) = ⊥ := by
  rcases i with ⟨k,n,r⟩
  rcases j with ⟨l,m,s⟩
  let z : Algebra I := (endpointSlot (k,n,r) =ᴮ endpointSlot (l,m,s))
  have hk : z ≤ (bSet.of_nat k : Name I) =ᴮ bSet.of_nat l := bSet.eq_of_eq_pair_left
  have ht : z ≤ bSet.pair (bSet.of_nat n : Name I) (bSet.of_nat r.toNat) =ᴮ
      bSet.pair (bSet.of_nat m) (bSet.of_nat s.toNat) := bSet.eq_of_eq_pair_right
  have hn : z ≤ (bSet.of_nat n : Name I) =ᴮ bSet.of_nat m := ht.trans bSet.eq_of_eq_pair_left
  have hr : z ≤ (bSet.of_nat r.toNat : Name I) =ᴮ bSet.of_nat s.toNat := ht.trans bSet.eq_of_eq_pair_right
  change z = ⊥
  apply le_antisymm _ bot_le
  by_cases hkl : k = l
  · by_cases hnm : n = m
    · have hrs : r ≠ s := fun he => h (Prod.ext hkl (Prod.ext hnm he))
      have hNat : r.toNat ≠ s.toNat := fun he => hrs (boolToNat_inj he)
      exact hr.trans_eq (bSet.of_nat_inj' hNat)
    · exact hn.trans_eq (bSet.of_nat_inj' hnm)
  · exact hk.trans_eq (bSet.of_nat_inj' hkl)

private def endpointDomain (I : Type) : Name I := bSet.check'' (fun i : Slot => endpointSlot i)

private def endpointAnswer {I : Type} (a b : ℕ → ℕ → Name I) (i : (endpointDomain I).type) : Name I :=
  let i : Slot := i
  if i.2.2 then b i.1 i.2.1 else a i.1 i.2.1

private theorem endpointAnswer_congr {I : Type} (a b : ℕ → ℕ → Name I)
    (i j : (endpointDomain I).type) :
    ((endpointDomain I).func i =ᴮ (endpointDomain I).func j) ≤ (endpointAnswer a b i =ᴮ endpointAnswer a b j) := by
  by_cases h : i = j
  · subst j
    exact le_top.trans bSet.bv_refl
  · exact (endpointSlot_neq (I := I) h).le.trans bot_le

private def namedIntervalGraph {I : Type} (a b : ℕ → ℕ → Name I) : Name I :=
  bSet.functionMk (endpointAnswer a b) (endpointAnswer_congr a b)

private theorem namedIntervalGraph_at {I : Type} (a b : ℕ → ℕ → Name I) (k n : ℕ) (r : Bool) :
    (⊤ : Algebra I) ≤ bSet.pair (endpointSlot (k,n,r)) (if r then b k n else a k n) ∈ᴮ namedIntervalGraph a b := by
  let i : (endpointDomain I).type := (k,n,r)
  have h := bSet.functionMk_self (u := endpointDomain I) (F := endpointAnswer a b)
    (h_congr := endpointAnswer_congr a b) (i := i)
  exact h

/-- Named rational endpoints with a Boolean dyadic budget give an internal
valid rational-interval graph that covers all the same named points. -/
theorem exists_rationalCoverGraph_of_namedIntervals {I : Type}
    (Γ : Algebra I) (a b : ℕ → ℕ → Name I)
    (ha : ∀ k n, Γ ≤ a k n ∈ᴮ rationalNameCarrier I) (hb : ∀ k n, Γ ≤ b k n ∈ᴮ rationalNameCarrier I)
    (hBudget : Γ ≤ namedRationalIntervalCoverBudgetValue a b) :
    ∃ f : Name I, Γ ≤ rationalCoverGraphValid f ∧
      ∀ z : Name I, Γ ⊓ namedRationalIntervalCoverValue a b z ≤ rationalCoverGraphCovers f z := by
  let f := namedIntervalGraph a b
  have hFunc : (⊤ : Algebra I) ≤ bSet.is_func f :=
    bSet.functionMk_is_func (endpointAnswer a b) (endpointAnswer_congr a b)
  have hleft (k n : ℕ) : (⊤ : Algebra I) ≤ bSet.pair (endpointSlot (k,n,false)) (a k n) ∈ᴮ f :=
    namedIntervalGraph_at a b k n false
  have hright (k n : ℕ) : (⊤ : Algebra I) ≤ bSet.pair (endpointSlot (k,n,true)) (b k n) ∈ᴮ f :=
    namedIntervalGraph_at a b k n true
  refine ⟨f,?_,?_⟩
  · unfold rationalCoverGraphValid
    refine le_inf (le_inf (le_top.trans hFunc) ?_) ?_
    · refine le_iInf fun k => le_iInf fun n => le_iInf fun r => ?_
      cases r
      · exact le_iSup_of_le (a k n) (le_inf (ha k n) (le_top.trans (hleft k n)))
      · exact le_iSup_of_le (b k n) (le_inf (hb k n) (le_top.trans (hright k n)))
    · refine le_iInf fun k => le_iInf fun m => ?_
      unfold namedRationalIntervalCoverBudgetValue at hBudget
      refine ((hBudget.trans (iInf_le _ k)).trans (iInf_le _ m)).trans (iSup_mono fun p => ?_)
      refine le_iInf fun n => ?_
      let Δ := ⨅ j : Fin m, (a k j.val =ᴮ rationalNameTag (p.val j).1) ⊓
        (b k j.val =ᴮ rationalNameTag (p.val j).2)
      have he : Δ ≤ (a k n.val =ᴮ rationalNameTag (p.val n).1) ⊓
          (b k n.val =ᴮ rationalNameTag (p.val n).2) := iInf_le _ n
      have hl := bSet.mem_congr (bSet.pair_congr bSet.bv_refl (he.trans inf_le_left)) bSet.bv_refl
        (le_top.trans (hleft k n.val) : Δ ≤ bSet.pair (endpointSlot (k,n.val,false)) (a k n.val) ∈ᴮ f)
      have hr := bSet.mem_congr (bSet.pair_congr bSet.bv_refl (he.trans inf_le_right)) bSet.bv_refl
        (le_top.trans (hright k n.val) : Δ ≤ bSet.pair (endpointSlot (k,n.val,true)) (b k n.val) ∈ᴮ f)
      exact le_inf hl hr
  · intro z
    apply inf_le_right.trans
    unfold namedRationalIntervalCoverValue rationalCoverGraphCovers
    refine le_iInf fun k => (iInf_le _ k).trans ?_
    refine iSup_le fun n => le_iSup_of_le n (le_iSup_of_le (a k n) (le_iSup_of_le (b k n) ?_))
    exact le_inf (le_inf (le_top.trans (hleft k n)) (le_top.trans (hright k n))) le_rfl

#print axioms exists_rationalCoverGraph_of_namedIntervals

end A4RationalCovers
