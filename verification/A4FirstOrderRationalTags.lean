import A4FirstOrderNaturalNumberCodes

/-! The first-order definition of the project's existing rational tags,
including the positive-precision carrier. -/

open Fol Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private allNat exNat allNat_realize exNat_realize row successor natRow from A4FirstOrderNaturalAddition
open private truth truth_inf truth_iSup from A4LearningCutFormula
open private addName mulName coprimeFormula naturalOperation_truth natZero_eq_empty natEQ_checked
  natLT_checked truth_compl truth_sup from A4FirstOrderNaturalNumberCodes

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

private def intMagnitudeCode (negative : Bool) : F 3 :=
  if negative then
    exNat (exNat (bd_and (successor (v 1) (v 2))
      (bd_and (row (v 4) (v 1) (v 1) (v 0)) (successor (v 0) (v 3)))))
  else row (v 2) (v 0) (v 0) (v 1)

private def magnitudeNum (negative : Bool) (n : ℕ) : ℤ :=
  if negative then -(n : ℤ) else n

private theorem positiveCode (n : ℕ) : Equiv.intEquivNat (magnitudeNum false n) = 2*n := rfl

private theorem negativeCode (k : ℕ) : Equiv.intEquivNat (magnitudeNum true (k+1)) = 2*k+1 := rfl

private theorem intMagnitudeCode_checked (negative : Bool) (n z : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat n) (DVec.cons (bSet.of_nat z) (DVec.cons (addName B) DVec.nil)))
      (intMagnitudeCode negative) DVec.nil =
      truth ((negative = true → 0 < n) ∧ z = Equiv.intEquivNat (magnitudeNum negative n)) := by
  have hs (m : ℕ) : bSet.succ (bSet.of_nat m : bSet B) = bSet.of_nat (m+1) :=
    bSet.check_succ_eq_succ_check.symm
  cases negative
  · simp only [intMagnitudeCode,Bool.false_eq_true,if_false,row,boolean_realize_bounded_formula_mem',
      boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth]
    change ((natRow n n z : bSet B) ∈ᴮ addName B) = _
    rw [naturalOperation_truth]
    simp only [positiveCode,two_mul,false_implies,true_and]
  · simp only [intMagnitudeCode,if_true,exNat_realize,successor,row,PaperFormula.realize_instantiate,DVec.map,
      natSuccFormula_realize,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
      boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,hs]
    change (⨆ k : ℕ, ⨆ d : ℕ, ((bSet.of_nat n : bSet B) =ᴮ bSet.of_nat (k+1)) ⊓
      ((natRow k k d ∈ᴮ addName B) ⊓ ((bSet.of_nat z : bSet B) =ᴮ bSet.of_nat (d+1)))) = _
    simp only [natEQ_checked,naturalOperation_truth,truth_inf,truth_iSup]
    congr 1
    apply propext
    constructor
    · rintro ⟨k,d,hk,hd,hz⟩
      subst n
      subst d
      exact ⟨fun _ => Nat.succ_pos k,by simpa only [negativeCode,two_mul] using hz⟩
    · intro h
      cases n with
      | zero => exact (Nat.lt_irrefl 0 (h.1 trivial)).elim
      | succ k =>
        refine ⟨k,k+k,rfl,rfl,?_⟩
        simpa only [negativeCode,two_mul] using h.2

/-- A reduced signed rational representation for an existing checked tag.
Arguments are tag, absolute numerator, denominator, addition, multiplication. -/
def rationalTagRepresentation (negative : Bool) : F 5 :=
  bd_and (mem' ∅' (v 2))
    (bd_and (PaperFormula.instantiate coprimeFormula (DVec.cons (v 1) (DVec.cons (v 2) (DVec.cons (v 4) DVec.nil))))
      (exNat (bd_and
        (PaperFormula.instantiate (intMagnitudeCode negative)
          (DVec.cons (v 2) (DVec.cons (v 0) (DVec.cons (v 4) DVec.nil))))
        (PaperFormula.instantiate natPairCodeFormula
          (DVec.cons (v 0) (DVec.cons (v 3) (DVec.cons (v 1)
            (DVec.cons (v 4) (DVec.cons (v 5) DVec.nil)))))))))

private theorem natPairCode_as_truth (a b c : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b) (DVec.cons (bSet.of_nat c)
        (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil))))) natPairCodeFormula DVec.nil =
      truth (c = Nat.pair a b) := by
  rw [natPairCodeFormula_checked]
  by_cases h : c = Nat.pair a b <;> simp [truth,h]

private theorem coprime_as_truth (a b : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b) (DVec.cons (mulName B) DVec.nil)))
      coprimeFormula DVec.nil = truth (a.Coprime b) := by
  rw [natCoprimeFormula_checked]
  by_cases h : a.Coprime b <;> simp [truth,h]

theorem rationalTagRepresentation_checked (negative : Bool) (c n d : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat c) (DVec.cons (bSet.of_nat n) (DVec.cons (bSet.of_nat d)
        (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))))
      (rationalTagRepresentation negative) DVec.nil =
      truth (0 < d ∧ n.Coprime d ∧ (negative = true → 0 < n) ∧
        c = Nat.pair (Equiv.intEquivNat (magnitudeNum negative n)) d) := by
  simp only [rationalTagRepresentation,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,boolean_realize_bounded_term_emptyset',
    DVec.nth,exNat_realize,natZero_eq_empty,natLT_checked,coprime_as_truth,
    intMagnitudeCode_checked,natPairCode_as_truth,truth_inf,truth_iSup]
  congr 1
  apply propext
  constructor
  · rintro ⟨hd,hcop,k,⟨hsgn,hk⟩,hc⟩
    exact ⟨hd,hcop,hsgn,hk ▸ hc⟩
  · rintro ⟨hd,hcop,hsgn,hc⟩
    exact ⟨hd,hcop,_,⟨hsgn,rfl⟩,hc⟩

private theorem rat_encode_eq (q : ℚ) :
    Encodable.encode q = Nat.pair (Equiv.intEquivNat q.num) q.den := rfl

private theorem magnitudeNum_natAbs (negative : Bool) (n : ℕ) : (magnitudeNum negative n).natAbs = n := by
  cases negative <;> simp [magnitudeNum]

/-- Meta-level recognition of the literal current natural codes. -/
theorem exists_reducedMagnitude_iff (c : ℕ) :
    (∃ negative : Bool, ∃ n d : ℕ, 0 < d ∧ n.Coprime d ∧ (negative = true → 0 < n) ∧
      c = Nat.pair (Equiv.intEquivNat (magnitudeNum negative n)) d) ↔
      ∃ q : ℚ, c = Encodable.encode q := by
  constructor
  · rintro ⟨negative,n,d,hd,hcop,_,hc⟩
    let q : ℚ := ⟨magnitudeNum negative n,d,Nat.ne_of_gt hd,by rwa [magnitudeNum_natAbs]⟩
    exact ⟨q,hc.trans (rat_encode_eq q).symm⟩
  · rintro ⟨q,rfl⟩
    cases h : q.num with
    | ofNat n =>
      have hred := q.reduced
      rw [h] at hred
      exact ⟨false,n,q.den,q.pos,hred,by simp,by rw [rat_encode_eq,h]; rfl⟩
    | negSucc n =>
      have hred := q.reduced
      rw [h] at hred
      exact ⟨true,n+1,q.den,q.pos,hred,fun _ => Nat.succ_pos n,by rw [rat_encode_eq,h]; rfl⟩

theorem exists_positiveMagnitude_iff (c : ℕ) :
    (∃ n d : ℕ, 0 < n ∧ 0 < d ∧ n.Coprime d ∧
      c = Nat.pair (Equiv.intEquivNat (n : ℤ)) d) ↔
      ∃ q : {q : ℚ // 0 < q}, c = Encodable.encode q.val := by
  constructor
  · rintro ⟨n,d,hn,hd,hcop,hc⟩
    let q : ℚ := ⟨n,d,Nat.ne_of_gt hd,hcop⟩
    have hq : 0 < q := Rat.num_pos.mp (by
      change (0 : ℤ) < (n : ℤ)
      exact Int.ofNat_lt.mpr hn)
    exact ⟨⟨q,hq⟩,hc.trans (rat_encode_eq q).symm⟩
  · rintro ⟨⟨q,hq⟩,rfl⟩
    have hn : 0 < q.num := Rat.num_pos.mpr hq
    cases h : q.num with
    | ofNat n =>
      have hp : 0 < n := Int.ofNat_lt.mp (by simpa only [h] using hn)
      have hred := q.reduced
      rw [h] at hred
      exact ⟨n,q.den,hp,q.pos,hred,by change Encodable.encode q = _; rw [rat_encode_eq,h]; rfl⟩
    | negSucc n =>
      rw [h] at hn
      omega

open private forall_iff_mem_eq from A4FirstOrderNaturalArithmetic

private def rationalCodeFormula : F 3 :=
  bd_or
    (exNat (exNat (PaperFormula.instantiate (rationalTagRepresentation false)
      (DVec.cons (v 2) (DVec.cons (v 1) (DVec.cons (v 0) (DVec.cons (v 3) (DVec.cons (v 4) DVec.nil))))))))
    (exNat (exNat (PaperFormula.instantiate (rationalTagRepresentation true)
      (DVec.cons (v 2) (DVec.cons (v 1) (DVec.cons (v 0) (DVec.cons (v 3) (DVec.cons (v 4) DVec.nil))))))))

private def positiveRationalCodeFormula : F 3 :=
  exNat (exNat (bd_and (mem' ∅' (v 1))
    (PaperFormula.instantiate (rationalTagRepresentation false)
      (DVec.cons (v 2) (DVec.cons (v 1) (DVec.cons (v 0) (DVec.cons (v 3) (DVec.cons (v 4) DVec.nil))))))))

private theorem rationalCodeFormula_checked (c : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat c) (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))
      rationalCodeFormula DVec.nil = truth (∃ q : ℚ, c = Encodable.encode q) := by
  simp only [rationalCodeFormula,boolean_realize_bounded_formula_or,exNat_realize,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,
    rationalTagRepresentation_checked,truth_iSup,truth_sup]
  congr 1
  rw [← exists_reducedMagnitude_iff]
  apply propext
  constructor
  · rintro (⟨n,d,hd,hcop,hn,hc⟩ | ⟨n,d,hd,hcop,hn,hc⟩)
    · exact ⟨false,n,d,hd,hcop,hn,hc⟩
    · exact ⟨true,n,d,hd,hcop,fun _ => hn trivial,hc⟩
  · rintro ⟨b,n,d,hd,hcop,hn,hc⟩
    cases b
    · exact Or.inl ⟨n,d,hd,hcop,hn,hc⟩
    · exact Or.inr ⟨n,d,hd,hcop,fun _ => hn rfl,hc⟩

private theorem positiveRationalCodeFormula_checked (c : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat c) (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))
      positiveRationalCodeFormula DVec.nil = truth (∃ q : {q : ℚ // 0 < q}, c = Encodable.encode q.val) := by
  simp only [positiveRationalCodeFormula,exNat_realize,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,
    boolean_realize_bounded_term_emptyset',DVec.nth,natZero_eq_empty,natLT_checked,
    rationalTagRepresentation_checked,truth_iSup,truth_inf,Bool.false_eq_true,false_implies,true_and]
  congr 1
  rw [← exists_positiveMagnitude_iff]
  rfl

private def codeCarrierFormula (test : F 3) : F 3 :=
  bd_all (bd_biimp (mem' (v 0) (v 1))
    (exNat (bd_and (bd_equal (v 1) (v 0))
      (PaperFormula.instantiate test (DVec.cons (v 0) (DVec.cons (v 3) (DVec.cons (v 4) DVec.nil)))))))

/-- Defines the existing rational carrier from internal elementary arithmetic. -/
def rationalCarrierFormula : F 3 := codeCarrierFormula rationalCodeFormula

/-- Defines the actual carrier of positive error tolerances. -/
def positiveRationalCarrierFormula : F 3 := codeCarrierFormula positiveRationalCodeFormula

def modelPositiveRationalCarrier (B : Type) [NontrivialCompleteBooleanAlgebra B] : bSet B :=
  bSet.check'' (fun q : {q : ℚ // 0 < q} => modelRationalNameTag q.val)

private theorem range_truth_mem {α : Type} (code : α → ℕ) (z : bSet B) :
    (⨆ c : ℕ, (z =ᴮ bSet.of_nat c) ⊓ truth (∃ a, c = code a)) =
      (z ∈ᴮ bSet.check'' (fun a => bSet.of_nat (code a))) := by
  rw [bSet.mem_unfold]
  change (⨆ c : ℕ, (z =ᴮ bSet.of_nat c) ⊓ truth (∃ a, c = code a)) =
    ⨆ a : α, (⊤ : B) ⊓ (z =ᴮ bSet.of_nat (code a))
  apply le_antisymm
  · apply iSup_le
    intro c
    by_cases h : ∃ a, c = code a
    · obtain ⟨a,rfl⟩ := h
      rw [truth,if_pos ⟨a,rfl⟩,inf_top_eq]
      exact le_iSup_of_le a (le_inf le_top le_rfl)
    · rw [truth,if_neg h,inf_bot_eq]
      exact bot_le
  · apply iSup_le
    intro a
    apply le_iSup_of_le (code a)
    rw [truth,if_pos ⟨a,rfl⟩,top_inf_eq,inf_top_eq]

private theorem codeCarrierFormula_realize {α : Type} (test : F 3) (code : α → ℕ) (Q : bSet B)
    (h : ∀ c : ℕ, boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat c) (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil))) test DVec.nil =
      truth (∃ a, c = code a)) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons Q (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))
      (codeCarrierFormula test) DVec.nil = (Q =ᴮ bSet.check'' (fun a => bSet.of_nat (code a))) := by
  simp only [codeCarrierFormula,bd_biimp,exNat_realize,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term,DVec.nth,V_forall,V_eq,h,range_truth_mem]
  exact forall_iff_mem_eq _ _

theorem rationalCarrierFormula_realize (Q : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons Q (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))
      rationalCarrierFormula DVec.nil = (Q =ᴮ modelRationalNameCarrier B) :=
  codeCarrierFormula_realize rationalCodeFormula (Encodable.encode : ℚ → ℕ) Q rationalCodeFormula_checked

theorem positiveRationalCarrierFormula_realize (Q : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons Q (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))
      positiveRationalCarrierFormula DVec.nil = (Q =ᴮ modelPositiveRationalCarrier B) :=
  codeCarrierFormula_realize positiveRationalCodeFormula (fun q : {q : ℚ // 0 < q} => Encodable.encode q.val)
    Q positiveRationalCodeFormula_checked

#print axioms rationalTagRepresentation_checked
#print axioms rationalCarrierFormula_realize
#print axioms positiveRationalCarrierFormula_realize

end A4NaturalFormula
