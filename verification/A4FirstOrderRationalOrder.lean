import A4FirstOrderRationalTags

/-! The original checked rational order is defined by internally comparing
cross products of the two reduced signed encodings. -/

open Fol Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private exNat exNat_realize row natRow from A4FirstOrderNaturalAddition
open private truth truth_inf truth_iSup from A4LearningCutFormula
open private addName mulName naturalOperation_truth natLT_checked truth_sup from A4FirstOrderNaturalNumberCodes
open private magnitudeNum rat_encode_eq magnitudeNum_natAbs from A4FirstOrderRationalTags
open private forall_iff_mem_eq from A4FirstOrderNaturalArithmetic

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

private def productLTFormula : F 5 :=
  exNat (exNat (bd_and (row (v 6) (v 2) (v 3) (v 1))
    (bd_and (row (v 6) (v 4) (v 5) (v 0)) (mem' (v 1) (v 0)))))

private theorem productLTFormula_checked (a b c d : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b) (DVec.cons (bSet.of_nat c)
        (DVec.cons (bSet.of_nat d) (DVec.cons (mulName B) DVec.nil)))))
      productLTFormula DVec.nil = truth (a*b < c*d) := by
  simp only [productLTFormula,exNat_realize,boolean_realize_bounded_formula_and,row,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',boolean_realize_bounded_term,
    DVec.nth,natLT_checked]
  change (⨆ x : ℕ, ⨆ y : ℕ, (natRow a b x ∈ᴮ mulName B) ⊓
     ((natRow c d y ∈ᴮ mulName B) ⊓ truth (x<y))) = _
  simp only [naturalOperation_truth,truth_inf,truth_iSup]
  congr 1
  apply propext
  constructor
  · rintro ⟨x,y,rfl,rfl,h⟩
    exact h
  · intro h
    exact ⟨a*b,c*d,rfl,rfl,h⟩

private def crossLTFormula (bp bq : Bool) : F 8 :=
  match bp,bq with
  | false,false => PaperFormula.instantiate productLTFormula
      (DVec.cons (v 3) (DVec.cons (v 0) (DVec.cons (v 1) (DVec.cons (v 2) (DVec.cons (v 7) DVec.nil)))))
  | true,true => PaperFormula.instantiate productLTFormula
      (DVec.cons (v 1) (DVec.cons (v 2) (DVec.cons (v 3) (DVec.cons (v 0) (DVec.cons (v 7) DVec.nil)))))
  | true,false => bd_equal ∅' ∅'
  | false,true => bd_falsum

private def signedCrossLT (bp bq : Bool) (np dp nq dq : ℕ) : Prop :=
  match bp,bq with
  | false,false => np*dq < nq*dp
  | true,true => nq*dp < np*dq
  | true,false => True
  | false,true => False

private theorem crossLTFormula_checked (bp bq : Bool) (np dp nq dq p q : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat dq) (DVec.cons (bSet.of_nat nq) (DVec.cons (bSet.of_nat dp)
        (DVec.cons (bSet.of_nat np) (DVec.cons (bSet.of_nat p) (DVec.cons (bSet.of_nat q)
          (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil))))))))
      (crossLTFormula bp bq) DVec.nil = truth (signedCrossLT bp bq np dp nq dq) := by
  cases bp <;> cases bq <;>
    simp only [crossLTFormula,signedCrossLT,PaperFormula.realize_instantiate,DVec.map,
      boolean_realize_bounded_term,DVec.nth,boolean_realize_bounded_formula,
      boolean_realize_bounded_term_emptyset',V_eq,productLTFormula_checked]
  · rw [truth,if_neg not_false]
  · rw [truth,if_pos trivial]
    exact le_antisymm le_top bSet.bv_refl

private def rationalLTCase (bp bq : Bool) : F 4 :=
  exNat (exNat (exNat (exNat
    (bd_and
      (PaperFormula.instantiate (rationalTagRepresentation bp)
        (DVec.cons (v 4) (DVec.cons (v 3) (DVec.cons (v 2) (DVec.cons (v 6) (DVec.cons (v 7) DVec.nil))))))
      (bd_and
        (PaperFormula.instantiate (rationalTagRepresentation bq)
          (DVec.cons (v 5) (DVec.cons (v 1) (DVec.cons (v 0) (DVec.cons (v 6) (DVec.cons (v 7) DVec.nil))))))
        (crossLTFormula bp bq))))))

/-- The parameters are the two checked codes, addition and multiplication. -/
def rationalLTCodeFormula : F 4 :=
  bd_or (rationalLTCase false false)
    (bd_or (rationalLTCase true true) (rationalLTCase true false))

private def Rep (negative : Bool) (c n d : ℕ) : Prop :=
  0 < d ∧ n.Coprime d ∧ (negative = true → 0 < n) ∧
    c = Nat.pair (Equiv.intEquivNat (magnitudeNum negative n)) d

private theorem Rep.rat (h : Rep negative c n d) :
    ∃ q : ℚ, c = Encodable.encode q ∧ q.num = magnitudeNum negative n ∧ q.den = d := by
  let q : ℚ := ⟨magnitudeNum negative n,d,Nat.ne_of_gt h.1,by rw [magnitudeNum_natAbs]; exact h.2.1⟩
  exact ⟨q,h.2.2.2.trans (rat_encode_eq q).symm,rfl,rfl⟩

private theorem rep_rat (q : ℚ) :
    ∃ b : Bool, ∃ n d : ℕ, Rep b (Encodable.encode q) n d ∧
      q.num = magnitudeNum b n ∧ q.den = d := by
  obtain ⟨b,n,d,h⟩ := (exists_reducedMagnitude_iff (Encodable.encode q)).mpr ⟨q,rfl⟩
  obtain ⟨p,hp,hn,hd⟩ := (show Rep b (Encodable.encode q) n d from h).rat
  have he : q = p := Encodable.encode_injective hp
  exact ⟨b,n,d,h,he.symm ▸ hn,he.symm ▸ hd⟩

private theorem rat_lt_cross (bp bq : Bool) {p q : ℚ} {np dp nq dq : ℕ}
    (hp : p.num = magnitudeNum bp np) (hq : q.num = magnitudeNum bq nq)
    (hdp : p.den = dp) (hdq : q.den = dq)
    (pPos : bp = true → 0 < np) (qPos : bq = true → 0 < nq) :
    p < q ↔ signedCrossLT bp bq np dp nq dq := by
  have hpD : 0 < dp := hdp ▸ p.pos
  have hqD : 0 < dq := hdq ▸ q.pos
  rw [Rat.lt_iff,hp,hq,hdp,hdq]
  cases bp <;> cases bq <;> simp only [signedCrossLT,magnitudeNum,Bool.false_eq_true,if_false,if_true]
  · exact_mod_cast (Iff.rfl : np*dq < nq*dp ↔ np*dq < nq*dp)
  · have hl : (0 : ℤ) ≤ (np : ℤ) * (dq : ℤ) := by positivity
    have hn : (0 : ℤ) < (nq : ℤ) * (dp : ℤ) :=
      mul_pos (Int.ofNat_lt.mpr (qPos rfl)) (Int.ofNat_lt.mpr hpD)
    have hr : -((nq : ℤ) * (dp : ℤ)) < 0 := neg_lt_zero.mpr hn
    rw [neg_mul]
    exact iff_false_intro (not_lt_of_ge (hr.le.trans hl))
  · have hn : (0 : ℤ) < (np : ℤ) * (dq : ℤ) :=
      mul_pos (Int.ofNat_lt.mpr (pPos rfl)) (Int.ofNat_lt.mpr hqD)
    have hl : -((np : ℤ) * (dq : ℤ)) < 0 := neg_lt_zero.mpr hn
    have hr : (0 : ℤ) ≤ (nq : ℤ) * (dp : ℤ) := by positivity
    rw [neg_mul]
    exact iff_true_intro (hl.trans_le hr)
  · rw [neg_mul,neg_mul,neg_lt_neg_iff]
    exact_mod_cast (Iff.rfl : nq*dp < np*dq ↔ nq*dp < np*dq)

private theorem rationalLTCase_checked (bp bq : Bool) (p q : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat p) (DVec.cons (bSet.of_nat q) (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil))))
      (rationalLTCase bp bq) DVec.nil =
      truth (∃ np dp nq dq : ℕ, Rep bp p np dp ∧ Rep bq q nq dq ∧ signedCrossLT bp bq np dp nq dq) := by
  simp only [rationalLTCase,exNat_realize,boolean_realize_bounded_formula_and,PaperFormula.realize_instantiate,
     DVec.map,boolean_realize_bounded_term,DVec.nth,rationalTagRepresentation_checked,crossLTFormula_checked,
     truth_inf,truth_iSup,Rep]

theorem rationalLTCodeFormula_checked (p q : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat p) (DVec.cons (bSet.of_nat q) (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil))))
      rationalLTCodeFormula DVec.nil =
      truth (∃ a b : ℚ, p = Encodable.encode a ∧ q = Encodable.encode b ∧ a < b) := by
  simp only [rationalLTCodeFormula,boolean_realize_bounded_formula_or,rationalLTCase_checked,truth_sup]
  congr 1
  apply propext
  have forward {bp bq : Bool} (h : ∃ np dp nq dq : ℕ, Rep bp p np dp ∧ Rep bq q nq dq ∧
      signedCrossLT bp bq np dp nq dq) :
      ∃ a b : ℚ, p = Encodable.encode a ∧ q = Encodable.encode b ∧ a < b := by
    obtain ⟨np,dp,nq,dq,hp,hq,h⟩ := h
    obtain ⟨a,ha,han,had⟩ := hp.rat
    obtain ⟨b,hb,hbn,hbd⟩ := hq.rat
    exact ⟨a,b,ha,hb,(rat_lt_cross bp bq han hbn had hbd hp.2.2.1 hq.2.2.1).mpr h⟩
  constructor
  · rintro (h | h | h) <;> exact forward h
  · rintro ⟨a,b,rfl,rfl,hab⟩
    obtain ⟨bp,np,dp,hp,han,had⟩ := rep_rat a
    obtain ⟨bq,nq,dq,hq,hbn,hbd⟩ := rep_rat b
    have hh := (rat_lt_cross bp bq han hbn had hbd hp.2.2.1 hq.2.2.1).mp hab
    cases bp <;> cases bq
    · exact Or.inl ⟨np,dp,nq,dq,hp,hq,hh⟩
    · exact False.elim hh
    · exact Or.inr (Or.inr ⟨np,dp,nq,dq,hp,hq,hh⟩)
    · exact Or.inr (Or.inl ⟨np,dp,nq,dq,hp,hq,hh⟩)

private theorem checkOrderedPair (x y : PSet) :
    (bSet.check (PSet.pSet_pair x y) : bSet B) = bSet.pair (bSet.check x) (bSet.check y) := by
  show bSet.check (PSet.insert (PSet.insert x ∅) (PSet.insert (PSet.insert x (PSet.insert y ∅)) ∅)) =
    bSet.insert1 (bSet.insert1 (bSet.check x) ∅)
      (bSet.insert1 (bSet.insert1 (bSet.check x) (bSet.insert1 (bSet.check y) ∅)) ∅)
  rw [bSet.check_insert,bSet.check_insert,bSet.check_insert,bSet.check_insert]
  simp [bSet.check_empty_eq_empty]

private def rationalOrderedPairFormula : F 3 :=
  exNat (exNat (bd_and (bd_equal (v 2) (pair' (v 1) (v 0)))
    (PaperFormula.instantiate rationalLTCodeFormula
      (DVec.cons (v 1) (DVec.cons (v 0) (DVec.cons (v 3) (DVec.cons (v 4) DVec.nil)))))))

private theorem rationalOrderedPairFormula_mem (z : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons z (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))
      rationalOrderedPairFormula DVec.nil = (z ∈ᴮ bSet.check rationalStrictOrderTable) := by
  simp only [rationalOrderedPairFormula,exNat_realize,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_formula,boolean_realize_bounded_term,
    boolean_realize_bounded_term_pair',DVec.nth,V_eq,rationalLTCodeFormula_checked]
  rw [bSet.mem_unfold]
  let R := (bSet.check rationalStrictOrderTable : bSet B)
  have hEntry (p : {p : ℚ × ℚ // p.1 < p.2}) :
      R.func p = bSet.pair (bSet.of_nat (Encodable.encode p.val.1)) (bSet.of_nat (Encodable.encode p.val.2)) :=
    checkOrderedPair _ _
  change (⨆ p : ℕ, ⨆ q : ℕ, (z =ᴮ bSet.pair (bSet.of_nat p) (bSet.of_nat q)) ⊓
    truth (∃ a b : ℚ, p = Encodable.encode a ∧ q = Encodable.encode b ∧ a < b)) =
    ⨆ p : {p : ℚ × ℚ // p.1 < p.2}, (⊤ : B) ⊓ (z =ᴮ R.func p)
  simp only [hEntry,top_inf_eq]
  apply le_antisymm
  · apply iSup_le
    intro p
    apply iSup_le
    intro q
    by_cases h : ∃ a b : ℚ, p = Encodable.encode a ∧ q = Encodable.encode b ∧ a < b
    · rw [truth,if_pos h,inf_top_eq]
      obtain ⟨a,b,rfl,rfl,hab⟩ := h
      exact le_iSup_of_le ⟨(a,b),hab⟩ le_rfl
    · rw [truth,if_neg h,inf_bot_eq]
      exact bot_le
  · apply iSup_le
    rintro ⟨⟨a,b⟩,hab⟩
    apply le_iSup_of_le (Encodable.encode a)
    apply le_iSup_of_le (Encodable.encode b)
    rw [truth,if_pos ⟨a,b,rfl,rfl,hab⟩,inf_top_eq]

/-- Binds the strict rational order table, with addition and multiplication
supplied by the first-order semiring-graph specification. -/
def rationalOrderGraphFormula : F 3 :=
  bd_all (bd_biimp (mem' (v 0) (v 1))
    (PaperFormula.instantiate rationalOrderedPairFormula
      (DVec.cons (v 0) (DVec.cons (v 2) (DVec.cons (v 3) DVec.nil)))))

theorem rationalOrderGraphFormula_realize (R : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons R (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))
      rationalOrderGraphFormula DVec.nil = (R =ᴮ bSet.check rationalStrictOrderTable) := by
  simp only [rationalOrderGraphFormula,bd_biimp,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term,DVec.nth,V_forall,rationalOrderedPairFormula_mem]
  exact forall_iff_mem_eq _ _

#print axioms rationalLTCodeFormula_checked
#print axioms rationalOrderGraphFormula_realize

end A4NaturalFormula
