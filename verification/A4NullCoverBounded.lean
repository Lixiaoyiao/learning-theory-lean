import A4NullCoverCodes

/-! A checked row relation gives the bounded formulas for cylinder membership. -/

open LeanPapers.DirectSums.Risk
open Fol bSet Lattice
open scoped bSet Flypitch Classical

noncomputable section

private abbrev RealName (I : Type) := bSet (RandomRealProbabilityAlgebra I)

private def wordBitSet (p : List Bool) (v : Bool) : PSet :=
  PSet.mk {i : Fin p.length // p.get i = v} (fun i => PSet.ofNat i.val.val)

private def avoidsBits {I : Type} (real bits : RealName I) : RandomRealProbabilityAlgebra I :=
  ⨅ i : RealName I, (i ∈ᴮ bits) ⟹ ((i ∈ᴮ real)ᶜ)

private theorem avoidsBits_congr {I : Type} (real : RealName I) : bSet.B_ext (avoidsBits real) :=
  bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp
    (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const))

private theorem positiveWordBits {I : Type} (real : RealName I) (p : List Bool) :
    ((bSet.check (wordBitSet p true) : RealName I) ⊆ᴮ real) =
      ⨅ i : {i : Fin p.length // p.get i = true}, bSet.of_nat i.val.val ∈ᴮ real := by
  rw [bSet.subset_unfold]
  change (⨅ i : {i : Fin p.length // p.get i = true},
    (⊤ : RandomRealProbabilityAlgebra I) ⟹ (bSet.of_nat i.val.val ∈ᴮ real)) = _
  simp only [top_imp]

private theorem negativeWordBits {I : Type} (real : RealName I) (p : List Bool) :
    avoidsBits real (bSet.check (wordBitSet p false)) =
      ⨅ i : {i : Fin p.length // p.get i = false}, (bSet.of_nat i.val.val ∈ᴮ real)ᶜ := by
  unfold avoidsBits
  refine (bSet.bounded_forall (v := bSet.check (wordBitSet p false))
    (ϕ := fun i : RealName I => (i ∈ᴮ real)ᶜ)
    (h_congr := bSet.B_ext_neg (h := bSet.B_ext_mem_left))).symm.trans ?_
  change (⨅ i : {i : Fin p.length // p.get i = false},
    (⊤ : RandomRealProbabilityAlgebra I) ⟹ ((bSet.of_nat i.val.val ∈ᴮ real)ᶜ)) = _
  simp only [top_imp]

/-- A prefix match is the internal membership test for its ones set and nonmembership
test for its zeros set. -/
theorem binaryWordValue_eq_bounded_formula {I : Type} (real : RealName I) (p : List Bool) :
    binaryWordValue (fun n => bSet.of_nat n ∈ᴮ real) p =
      ((bSet.check (wordBitSet p true) : RealName I) ⊆ᴮ real) ⊓
        avoidsBits real (bSet.check (wordBitSet p false)) := by
  unfold binaryWordValue
  rw [positiveWordBits,negativeWordBits]
  apply le_antisymm
  · apply le_inf
    · refine le_iInf fun i => ?_
      simpa only [i.property,if_true] using iInf_le
        (fun j : Fin p.length => if p.get j = true then bSet.of_nat j.val ∈ᴮ real else
          (bSet.of_nat j.val ∈ᴮ real)ᶜ) i.val
    · refine le_iInf fun i => ?_
      simpa only [i.property,Bool.false_eq_true,if_false] using iInf_le
        (fun j : Fin p.length => if p.get j = true then bSet.of_nat j.val ∈ᴮ real else
          (bSet.of_nat j.val ∈ᴮ real)ᶜ) i.val
  · refine le_iInf fun i => ?_
    cases h : p.get i
    · simp only [Bool.false_eq_true,if_false]
      exact inf_le_right.trans (iInf_le
        (fun j : {j : Fin p.length // p.get j = false} => (bSet.of_nat j.val.val ∈ᴮ real)ᶜ) ⟨i,h⟩)
    · simp only [if_true]
      exact inf_le_left.trans (iInf_le
        (fun j : {j : Fin p.length // p.get j = true} => bSet.of_nat j.val.val ∈ᴮ real) ⟨i,h⟩)

/-- A checked row gives its level, activation index, and sets of one and zero positions. -/
def binaryCoverRows : PSet :=
  PSet.mk (ℕ × List Bool) (fun (k,p) => PSet.pSet_pair (PSet.ofNat k)
    (PSet.pSet_pair (PSet.ofNat (binaryCoverBitIndex k p))
      (PSet.pSet_pair (wordBitSet p true) (wordBitSet p false))))

private def coverRow {I : Type} (k a b c : RealName I) : RealName I :=
  bSet.pair k (bSet.pair a (bSet.pair b c))

private theorem check_pair_of_rows {I : Type} (a b : PSet) :
    (bSet.check (PSet.pSet_pair a b) : RealName I) = bSet.pair (bSet.check a) (bSet.check b) := by
  show bSet.check (PSet.insert (PSet.insert a ∅) (PSet.insert (PSet.insert a (PSet.insert b ∅)) ∅)) =
    bSet.insert1 (bSet.insert1 (bSet.check a) ∅)
      (bSet.insert1 (bSet.insert1 (bSet.check a) (bSet.insert1 (bSet.check b) ∅)) ∅)
  rw [bSet.check_insert,bSet.check_insert,bSet.check_insert,bSet.check_insert]
  simp [bSet.check_empty_eq_empty]

private theorem binaryCoverRow_entry {I : Type} (q : ℕ × List Bool) :
    ((bSet.check binaryCoverRows : RealName I).func q) =
    coverRow (bSet.of_nat q.1) (bSet.of_nat (binaryCoverBitIndex q.1 q.2))
       (bSet.check (wordBitSet q.2 true)) (bSet.check (wordBitSet q.2 false)) := by
  change (bSet.check (PSet.pSet_pair (PSet.ofNat q.1)
    (PSet.pSet_pair (PSet.ofNat (binaryCoverBitIndex q.1 q.2))
      (PSet.pSet_pair (wordBitSet q.2 true) (wordBitSet q.2 false)))) : RealName I) = _
  simp only [check_pair_of_rows,coverRow]

private def acceptedRow {I : Type} (code real a b c : RealName I) : RandomRealProbabilityAlgebra I :=
  (a ∈ᴮ code) ⊓ ((b ⊆ᴮ real) ⊓ avoidsBits real c)

private def someCoverRow {I : Type} (code real k : RealName I) : RandomRealProbabilityAlgebra I :=
  ⨆ a : RealName I, ⨆ b : RealName I, ⨆ c : RealName I,
    (coverRow k a b c ∈ᴮ bSet.check binaryCoverRows) ⊓ acceptedRow code real a b c

private theorem someCoverRow_congr {I : Type} (code real : RealName I) :
    bSet.B_ext (someCoverRow code real) := by
  unfold someCoverRow coverRow
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_pair_mem_left bSet.B_ext_const)))

set_option maxHeartbeats 700000 in
private theorem someCoverRow_check_nat {I : Type} (code real : RealName I) (k : ℕ) :
    someCoverRow code real (bSet.of_nat k) =
      ⨆ p : List Bool, (bSet.of_nat (binaryCoverBitIndex k p) ∈ᴮ code) ⊓
        binaryWordValue (fun n => bSet.of_nat n ∈ᴮ real) p := by
  let R := (bSet.check binaryCoverRows : RealName I)
  have H (a b c : RealName I) :
      (coverRow (bSet.of_nat k) a b c ∈ᴮ R) =
        ⨆ q : ℕ × List Bool, coverRow (bSet.of_nat k) a b c =ᴮ R.func q := by
    rw [bSet.mem_unfold]
    exact iSup_congr (fun q => top_inf_eq _)
  unfold someCoverRow
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun c => ?_
    change (coverRow (bSet.of_nat k) a b c ∈ᴮ R) ⊓ acceptedRow code real a b c ≤ _
    rw [H,iSup_inf_eq']
    apply iSup_le
    intro q
    let Γ := (coverRow (bSet.of_nat k) a b c =ᴮ R.func q) ⊓ acceptedRow code real a b c
    have he : Γ ≤ coverRow (bSet.of_nat k) a b c =ᴮ
      coverRow (bSet.of_nat q.1) (bSet.of_nat (binaryCoverBitIndex q.1 q.2))
        (bSet.check (wordBitSet q.2 true)) (bSet.check (wordBitSet q.2 false)) :=
      inf_le_left.trans_eq (congrArg (fun s => coverRow (bSet.of_nat k) a b c =ᴮ s) (binaryCoverRow_entry q))
    have hFirst := bSet.pair_eq_pair_iff.mp he
    by_cases hq : k = q.1
    · have hSecond := bSet.pair_eq_pair_iff.mp hFirst.2
      have hRest := bSet.pair_eq_pair_iff.mp hSecond.2
      have hA : Γ ≤ bSet.of_nat (binaryCoverBitIndex q.1 q.2) ∈ᴮ code :=
        bSet.mem_congr hSecond.1 bSet.bv_refl (inf_le_right.trans inf_le_left)
      have hB : Γ ≤ (bSet.check (wordBitSet q.2 true) : RealName I) ⊆ᴮ real :=
        (le_inf hRest.1 (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans
          (bSet.B_ext_subset_left b _)
      have hC : Γ ≤ avoidsBits real (bSet.check (wordBitSet q.2 false)) :=
        (le_inf hRest.2 (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans
          (avoidsBits_congr real c _)
      have hA' : Γ ≤ bSet.of_nat (binaryCoverBitIndex k q.2) ∈ᴮ code :=
        hA.trans_eq (congrArg (fun k => bSet.of_nat (binaryCoverBitIndex k q.2) ∈ᴮ code) hq.symm)
      apply le_iSup_of_le q.2
      rw [binaryWordValue_eq_bounded_formula]
      exact le_inf hA' (le_inf hB hC)
    · have hbot : ((bSet.of_nat k : RealName I) =ᴮ bSet.of_nat q.1) = ⊥ :=
        bSet.check_bv_eq_bot_of_not_equiv (PSet.ofNat_inj hq)
      exact (hFirst.1.trans_eq hbot).trans bot_le
  · apply iSup_le
    intro p
    apply le_iSup_of_le (bSet.of_nat (binaryCoverBitIndex k p))
    apply le_iSup_of_le (bSet.check (wordBitSet p true))
    apply le_iSup_of_le (bSet.check (wordBitSet p false))
    have hm : (⊤ : RandomRealProbabilityAlgebra I) ≤
        coverRow (bSet.of_nat k) (bSet.of_nat (binaryCoverBitIndex k p))
          (bSet.check (wordBitSet p true)) (bSet.check (wordBitSet p false)) ∈ᴮ R := by
      rw [H]
      apply le_iSup_of_le (k,p)
      rw [binaryCoverRow_entry]
      exact bSet.bv_refl
    rw [binaryWordValue_eq_bounded_formula]
    exact le_inf (le_top.trans hm) le_rfl

/-- Coverage is a bounded set-theoretic formula over the internal natural numbers
and the checked cylinder lookup table. -/
theorem randomNullCodeCovers_eq_bounded_formula {I : Type} (code real : RealName I) :
    randomNullCodeCovers code real =
      ⨅ k : RealName I, (k ∈ᴮ bSet.omega) ⟹ someCoverRow code real k := by
  refine Eq.trans ?_ (bSet.bounded_forall (v := bSet.omega)
    (ϕ := someCoverRow code real) (h_congr := someCoverRow_congr code real))
  change randomNullCodeCovers code real =
    ⨅ k : ULift ℕ, (⊤ : RandomRealProbabilityAlgebra I) ⟹ someCoverRow code real (bSet.of_nat k.down)
  simp only [top_imp,someCoverRow_check_nat]
  unfold randomNullCodeCovers binaryCoveredValue
  exact le_antisymm (le_iInf fun k => iInf_le _ k.down) (le_iInf fun k => iInf_le _ (ULift.up k))

/-- A finite row describes its level, activation bit, and signed coordinate tests. -/
private def binaryCoverageRowFormula : bounded_formula L_ZFC 7 :=
  bd_and
    (mem' (pair' (bd_var ⟨3,by decide⟩)
      (pair' (bd_var ⟨2,by decide⟩) (pair' (bd_var ⟨1,by decide⟩) (bd_var ⟨0,by decide⟩))))
      (bd_var ⟨4,by decide⟩))
    (bd_and (mem' (bd_var ⟨2,by decide⟩) (bd_var ⟨5,by decide⟩))
      (bd_and (subset'' (bd_var ⟨1,by decide⟩) (bd_var ⟨6,by decide⟩))
        (bd_all (bd_imp (mem' (bd_var ⟨0,by decide⟩) (bd_var ⟨1,by decide⟩))
          (bd_not (mem' (bd_var ⟨0,by decide⟩) (bd_var ⟨7,by decide⟩)))))))

/-- Free variables are the checked row table, the code, and the tested real. -/
def binaryCoverageFormula : bounded_formula L_ZFC 3 :=
  bd_all (bd_imp (mem' (bd_var ⟨0,by decide⟩) ω')
    (bd_ex (bd_ex (bd_ex binaryCoverageRowFormula))))

/-- The first-order formula realizes the same coverage predicate used in the
fresh-coordinate and cardinal arguments. -/
theorem binaryCoverageFormula_realize {I : Type} (code real : RealName I) :
    boolean_realize_bounded_formula (S := V (RandomRealProbabilityAlgebra I))
      (DVec.cons (bSet.check binaryCoverRows) (DVec.cons code (DVec.cons real DVec.nil)))
      binaryCoverageFormula DVec.nil = randomNullCodeCovers code real := by
  rw [randomNullCodeCovers_eq_bounded_formula]
  simp only [binaryCoverageFormula,binaryCoverageRowFormula,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_not,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula_subset',
    boolean_realize_bounded_formula,boolean_realize_bounded_term_omega',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_forall,V_exists]
  rfl

#print axioms binaryWordValue_eq_bounded_formula
#print axioms randomNullCodeCovers_eq_bounded_formula
#print axioms binaryCoverageFormula_realize

end
