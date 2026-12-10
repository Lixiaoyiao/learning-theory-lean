import A4FirstOrderRationalOrder

/-! Exact rational multiplication on the reduced natural tags. -/

open Fol Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private exNat exNat_realize row natRow from A4FirstOrderNaturalAddition
open private truth truth_inf truth_iSup from A4LearningCutFormula
open private addName mulName naturalOperation_truth natEQ_checked natZero_eq_empty truth_sup from A4FirstOrderNaturalNumberCodes
open private magnitudeNum from A4FirstOrderRationalTags
open private Rep Rep.rat rep_rat from A4FirstOrderRationalOrder

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

private def threeFactorEqFormula : F 7 :=
  exNat (exNat (exNat
    (bd_and (row (v 9) (v 3) (v 4) (v 2))
      (bd_and (row (v 9) (v 6) (v 7) (v 1))
        (bd_and (row (v 9) (v 2) (v 5) (v 0))
          (row (v 9) (v 1) (v 8) (v 0)))))))

private theorem threeFactorEq_checked (a b c d e f : ℕ) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b)
      (DVec.cons (bSet.of_nat c) (DVec.cons (bSet.of_nat d) (DVec.cons (bSet.of_nat e)
        (DVec.cons (bSet.of_nat f) (DVec.cons (mulName B) DVec.nil)))))))
      threeFactorEqFormula DVec.nil = truth (a*b*c = d*e*f) := by
  simp only [threeFactorEqFormula,exNat_realize,boolean_realize_bounded_formula_and,row,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth]
  change (⨆ x : ℕ, ⨆ y : ℕ, ⨆ z : ℕ, (natRow a b x ∈ᴮ mulName B) ⊓
    ((natRow d e y ∈ᴮ mulName B) ⊓ ((natRow x c z ∈ᴮ mulName B) ⊓ (natRow y f z ∈ᴮ mulName B)))) = _
  simp only [naturalOperation_truth,truth_inf,truth_iSup]
  congr 1
  apply propext
  constructor
  · rintro ⟨x,y,z,rfl,rfl,rfl,h⟩
    exact h
  · intro h
    exact ⟨a*b,d*e,a*b*c,rfl,rfl,rfl,h⟩

private def productSignFormula (sa sb sc : Bool) : F 11 :=
  if sc = (Bool.xor sa sb) then bd_equal ∅' ∅' else bd_equal (v 1) ∅'

private theorem productSignFormula_checked (sa sb sc : Bool) (na da nb db nc dc a b c : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat dc) (DVec.cons (bSet.of_nat nc) (DVec.cons (bSet.of_nat db)
        (DVec.cons (bSet.of_nat nb) (DVec.cons (bSet.of_nat da) (DVec.cons (bSet.of_nat na)
        (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b) (DVec.cons (bSet.of_nat c)
        (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))))))))))
      (productSignFormula sa sb sc) DVec.nil = truth (sc = (Bool.xor sa sb) ∨ nc = 0) := by
  by_cases h : sc = (Bool.xor sa sb)
  · simp only [productSignFormula,h,if_true,boolean_realize_bounded_formula,boolean_realize_bounded_term_emptyset',V_eq,
      true_or,truth]
    exact le_antisymm le_top bSet.bv_refl
  · simp only [productSignFormula,h,if_false,boolean_realize_bounded_formula,boolean_realize_bounded_term_emptyset',
      boolean_realize_bounded_term,DVec.nth,V_eq,false_or,natZero_eq_empty,natEQ_checked]

private def signedProductCase (sa sb sc : Bool) : F 5 :=
  exNat (exNat (exNat (exNat (exNat (exNat
    (bd_and
      (PaperFormula.instantiate (rationalTagRepresentation sa)
        (DVec.cons (v 6) (DVec.cons (v 5) (DVec.cons (v 4) (DVec.cons (v 9) (DVec.cons (v 10) DVec.nil))))))
      (bd_and
        (PaperFormula.instantiate (rationalTagRepresentation sb)
          (DVec.cons (v 7) (DVec.cons (v 3) (DVec.cons (v 2) (DVec.cons (v 9) (DVec.cons (v 10) DVec.nil))))))
        (bd_and
          (PaperFormula.instantiate (rationalTagRepresentation sc)
            (DVec.cons (v 8) (DVec.cons (v 1) (DVec.cons (v 0) (DVec.cons (v 9) (DVec.cons (v 10) DVec.nil))))))
          (bd_and
            (PaperFormula.instantiate threeFactorEqFormula
              (DVec.cons (v 5) (DVec.cons (v 3) (DVec.cons (v 0) (DVec.cons (v 4) (DVec.cons (v 2)
                (DVec.cons (v 1) (DVec.cons (v 10) DVec.nil))))))))
            (productSignFormula sa sb sc))))))))))

/-- Tag multiplication with exact checked arithmetic. Arguments are the
two input codes, the output code, and the two natural operation graphs. -/
def rationalProductCodeFormula : F 5 :=
  bd_or (bd_or (signedProductCase false false false) (signedProductCase false false true))
    (bd_or (bd_or (signedProductCase false true false) (signedProductCase false true true))
      (bd_or (bd_or (signedProductCase true false false) (signedProductCase true false true))
        (bd_or (signedProductCase true true false) (signedProductCase true true true))))

private theorem magnitudeNum_mul (sa sb : Bool) (a b c : ℕ) :
    magnitudeNum sa a * magnitudeNum sb b * (c : ℤ) = magnitudeNum (Bool.xor sa sb) (a*b*c) := by
  cases sa <;> cases sb <;> simp [magnitudeNum, Nat.cast_mul]

private theorem magnitudeNum_scale (s : Bool) (a b c : ℕ) :
    magnitudeNum s c * ((a : ℤ) * (b : ℤ)) = magnitudeNum s (a*b*c) := by
  cases s <;> simp [magnitudeNum,Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc]

private theorem magnitudeNum_eq_iff (s t : Bool) (a b : ℕ) :
    magnitudeNum s a = magnitudeNum t b ↔ a = b ∧ (t = s ∨ b = 0) := by
  cases s <;> cases t <;> simp [magnitudeNum] <;> omega

private theorem rational_mul_cross (p q r : ℚ) :
    p*q = r ↔ (p.num * q.num) * (r.den : ℤ) = r.num * ((p.den : ℤ) * (q.den : ℤ)) := by
  have hp : ((p.num : ℚ)/(p.den : ℚ)) = p := Rat.num_div_den p
  have hq : ((q.num : ℚ)/(q.den : ℚ)) = q := Rat.num_div_den q
  have hr : ((r.num : ℚ)/(r.den : ℚ)) = r := Rat.num_div_den r
  calc
    p*q = r ↔ ((p.num : ℚ)*(q.num : ℚ))/((p.den : ℚ)*(q.den : ℚ)) = (r.num : ℚ)/(r.den : ℚ) := by
      rw [← div_mul_div_comm,hp,hq,hr]
    _ ↔ ((p.num : ℚ)*(q.num : ℚ))*(r.den : ℚ) = (r.num : ℚ)*((p.den : ℚ)*(q.den : ℚ)) :=
      div_eq_div_iff (by positivity) (by positivity)
    _ ↔ _ := by exact_mod_cast Iff.rfl

private theorem rat_mul_magnitudes {p q r : ℚ} {a b na da nb db nc dc : ℕ} {sa sb sc : Bool}
    (hpa : Rep sa a na da) (hqb : Rep sb b nb db)
    (hp : p.num = magnitudeNum sa na) (hq : q.num = magnitudeNum sb nb) (hr : r.num = magnitudeNum sc nc)
    (hdp : p.den = da) (hdq : q.den = db) (hdr : r.den = dc) :
    p*q = r ↔ na*nb*dc = da*db*nc ∧ (sc = (Bool.xor sa sb) ∨ nc = 0) := by
  rw [rational_mul_cross,hp,hq,hr,hdp,hdq,hdr,magnitudeNum_mul,magnitudeNum_scale,magnitudeNum_eq_iff]
  have hD : da*db*nc = 0 ↔ nc = 0 := by
    rw [Nat.mul_eq_zero]
    exact or_iff_right (Nat.ne_of_gt (Nat.mul_pos hpa.1 hqb.1))
  rw [hD]

private def ProductData (sa sb sc : Bool) (a b c : ℕ) : Prop :=
  ∃ na da nb db nc dc : ℕ, Rep sa a na da ∧ Rep sb b nb db ∧ Rep sc c nc dc ∧
    (na*nb*dc = da*db*nc ∧ (sc = (Bool.xor sa sb) ∨ nc = 0))

private theorem signedProductCase_checked (sa sb sc : Bool) (a b c : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b) (DVec.cons (bSet.of_nat c)
        (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))))
      (signedProductCase sa sb sc) DVec.nil = truth (ProductData sa sb sc a b c) := by
  simp only [signedProductCase,exNat_realize,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,rationalTagRepresentation_checked,
    threeFactorEq_checked,productSignFormula_checked,truth_inf,truth_iSup,ProductData,Rep]

theorem rationalProductCodeFormula_checked (a b c : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b) (DVec.cons (bSet.of_nat c)
        (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))))
      rationalProductCodeFormula DVec.nil =
      truth (∃ p q r : ℚ, a = Encodable.encode p ∧ b = Encodable.encode q ∧ c = Encodable.encode r ∧ p*q = r) := by
  simp only [rationalProductCodeFormula,boolean_realize_bounded_formula_or,signedProductCase_checked,truth_sup]
  congr 1
  apply propext
  have forward {sa sb sc : Bool} (h : ProductData sa sb sc a b c) :
      ∃ p q r : ℚ, a = Encodable.encode p ∧ b = Encodable.encode q ∧ c = Encodable.encode r ∧ p*q = r := by
    obtain ⟨na,da,nb,db,nc,dc,hpa,hqb,hrc,hmul⟩ := h
    obtain ⟨p,hp,hpn,hpd⟩ := Rep.rat hpa
    obtain ⟨q,hq,hqn,hqd⟩ := Rep.rat hqb
    obtain ⟨r,hr,hrn,hrd⟩ := Rep.rat hrc
    exact ⟨p,q,r,hp,hq,hr,(rat_mul_magnitudes hpa hqb hpn hqn hrn hpd hqd hrd).mpr hmul⟩
  constructor
  · rintro ((h | h) | ((h | h) | ((h | h) | (h | h)))) <;> exact forward h
  · rintro ⟨p,q,r,rfl,rfl,rfl,hmul⟩
    obtain ⟨sa,na,da,hpa,hpn,hpd⟩ := rep_rat p
    obtain ⟨sb,nb,db,hqb,hqn,hqd⟩ := rep_rat q
    obtain ⟨sc,nc,dc,hrc,hrn,hrd⟩ := rep_rat r
    have h := (rat_mul_magnitudes hpa hqb hpn hqn hrn hpd hqd hrd).mp hmul
    have hData : ProductData sa sb sc (Encodable.encode p) (Encodable.encode q) (Encodable.encode r) :=
      ⟨na,da,nb,db,nc,dc,hpa,hqb,hrc,h⟩
    cases sa <;> cases sb <;> cases sc <;> tauto

#print axioms rationalProductCodeFormula_checked

end A4NaturalFormula
