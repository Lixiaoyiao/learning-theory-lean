import A4FirstOrderRationalProduct

/-! Exact rational addition on the existing checked natural tags.
Cross multiplication reduces the signed equation to an equality of
two sums of nonnegative natural terms. -/

open Fol Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private exNat exNat_realize row natRow from A4FirstOrderNaturalAddition
open private truth truth_inf truth_iSup from A4LearningCutFormula
open private addName mulName naturalOperation_truth natZero_eq_empty truth_sup from A4FirstOrderNaturalNumberCodes
open private magnitudeNum from A4FirstOrderRationalTags
open private Rep Rep.rat rep_rat from A4FirstOrderRationalOrder

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

private def chosen {n : ℕ} (keep : Bool) (t : T n) : T n :=
  if keep then t else ∅'

private theorem chosen_realize {n : ℕ} (keep : Bool) (t : T n) (args : DVec (bSet B) n) :
    boolean_realize_bounded_term (S := V B) args (chosen keep t) DVec.nil =
      if keep then boolean_realize_bounded_term (S := V B) args t DVec.nil else (∅ : bSet B) := by
  cases keep <;> rfl


private def balanceFormula (sa sb sc : Bool) : F 4 :=
  exNat (exNat (exNat
    (bd_and (row (v 6) (chosen (!sa) (v 3)) (chosen (!sb) (v 4)) (v 2))
      (bd_and (row (v 6) (chosen sa (v 3)) (chosen sb (v 4)) (v 1))
        (bd_and (row (v 6) (v 2) (chosen sc (v 5)) (v 0))
          (row (v 6) (v 1) (chosen (!sc) (v 5)) (v 0)))))))

private def magnitudeBalance (sa sb sc : Bool) (a b c : ℕ) : Prop :=
  ((if !sa then a else 0) + (if !sb then b else 0)) + (if sc then c else 0) =
    ((if sa then a else 0) + (if sb then b else 0)) + (if !sc then c else 0)

private theorem balanceFormula_checked (sa sb sc : Bool) (a b c : ℕ) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons (bSet.of_nat a)
      (DVec.cons (bSet.of_nat b) (DVec.cons (bSet.of_nat c) (DVec.cons (addName B) DVec.nil))))
      (balanceFormula sa sb sc) DVec.nil = truth (magnitudeBalance sa sb sc a b c) := by
  simp only [balanceFormula,exNat_realize,boolean_realize_bounded_formula_and,row,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',chosen_realize,
    boolean_realize_bounded_term,DVec.nth]
  let ap := if !sa then a else 0
  let bp := if !sb then b else 0
  let an := if sa then a else 0
  let bn := if sb then b else 0
  let cn := if sc then c else 0
  let cp := if !sc then c else 0
  calc
    _ = (⨆ x : ℕ, ⨆ y : ℕ, ⨆ z : ℕ, (natRow ap bp x ∈ᴮ addName B) ⊓
      ((natRow an bn y ∈ᴮ addName B) ⊓ ((natRow x cn z ∈ᴮ addName B) ⊓ (natRow y cp z ∈ᴮ addName B)))) := by
      apply iSup_congr
      intro x
      apply iSup_congr
      intro y
      apply iSup_congr
      intro z
      have ht (keep : Bool) (n : ℕ) :
          (if keep then (bSet.of_nat n : bSet B) else (∅ : bSet B)) =
            bSet.of_nat (if keep then n else 0) := by
        cases keep
        · exact natZero_eq_empty
        · rfl
      have rowCongr (r : ℕ) {s t s' t' : bSet B} (hs : s = s') (ht : t = t') :
          (bSet.pair (bSet.pair s t) (bSet.of_nat r) ∈ᴮ addName B) =
            (bSet.pair (bSet.pair s' t') (bSet.of_nat r) ∈ᴮ addName B) := by
        rw [hs,ht]
      exact congrArg₂ (· ⊓ ·) (rowCongr x (ht (!sa) a) (ht (!sb) b))
        (congrArg₂ (· ⊓ ·) (rowCongr y (ht sa a) (ht sb b))
          (congrArg₂ (· ⊓ ·) (rowCongr z rfl (ht sc c)) (rowCongr z rfl (ht (!sc) c))))
    _ = _ := by
      simp only [naturalOperation_truth,truth_inf,truth_iSup]
      congr 1
      apply propext
      constructor
      · rintro ⟨x,y,z,hx,hy,hz,h⟩
        simpa only [hx,hy,hz] using h
      · intro h
        exact ⟨ap+bp,an+bn,ap+bp+cn,rfl,rfl,rfl,h⟩

private def tripleProductFormula : F 5 :=
  exNat (bd_and (row (v 5) (v 1) (v 2) (v 0)) (row (v 5) (v 0) (v 3) (v 4)))

private theorem tripleProductFormula_checked (a b c w : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b) (DVec.cons (bSet.of_nat c)
        (DVec.cons (bSet.of_nat w) (DVec.cons (mulName B) DVec.nil)))))
      tripleProductFormula DVec.nil = truth (w = a*b*c) := by
  simp only [tripleProductFormula,exNat_realize,boolean_realize_bounded_formula_and,row,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth]
  change (⨆ t : ℕ, (natRow a b t ∈ᴮ mulName B) ⊓ (natRow t c w ∈ᴮ mulName B)) = _
  simp only [naturalOperation_truth,truth_inf,truth_iSup]
  congr 1
  exact propext ⟨fun ⟨t,ht,hw⟩ => ht ▸ hw,fun hw => ⟨a*b,rfl,hw⟩⟩

private def tripleProduct {n : ℕ} (a b c w M : T n) : F n :=
  PaperFormula.instantiate tripleProductFormula
    (DVec.cons a (DVec.cons b (DVec.cons c (DVec.cons w (DVec.cons M DVec.nil)))))

private def additionMagnitudeFormula (sa sb sc : Bool) : F 8 :=
  exNat (exNat (exNat
    (bd_and (tripleProduct (v 3) (v 6) (v 8) (v 2) (v 10))
      (bd_and (tripleProduct (v 5) (v 4) (v 8) (v 1) (v 10))
        (bd_and (tripleProduct (v 7) (v 4) (v 6) (v 0) (v 10))
          (PaperFormula.instantiate (balanceFormula sa sb sc)
            (DVec.cons (v 2) (DVec.cons (v 1) (DVec.cons (v 0) (DVec.cons (v 9) DVec.nil))))))))))

private theorem additionMagnitudeFormula_checked (sa sb sc : Bool) (na da nb db nc dc : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat na) (DVec.cons (bSet.of_nat da) (DVec.cons (bSet.of_nat nb)
        (DVec.cons (bSet.of_nat db) (DVec.cons (bSet.of_nat nc) (DVec.cons (bSet.of_nat dc)
          (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil))))))))
      (additionMagnitudeFormula sa sb sc) DVec.nil =
      truth (magnitudeBalance sa sb sc (na*db*dc) (nb*da*dc) (nc*da*db)) := by
  simp only [additionMagnitudeFormula,tripleProduct,exNat_realize,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,
    tripleProductFormula_checked,balanceFormula_checked,truth_iSup,truth_inf]
  congr 1
  apply propext
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    simpa only [hx,hy,hz] using h
  · intro h
    exact ⟨na*db*dc,nb*da*dc,nc*da*db,rfl,rfl,rfl,h⟩

private def signedAdditionCase (sa sb sc : Bool) : F 5 :=
  let first : F 11 := PaperFormula.instantiate (rationalTagRepresentation sa)
    (.cons (v 6) (.cons (v 5) (.cons (v 4) (.cons (v 9) (.cons (v 10) .nil)))))
  let second : F 11 := PaperFormula.instantiate (rationalTagRepresentation sb)
    (.cons (v 7) (.cons (v 3) (.cons (v 2) (.cons (v 9) (.cons (v 10) .nil)))))
  let total : F 11 := PaperFormula.instantiate (rationalTagRepresentation sc)
    (.cons (v 8) (.cons (v 1) (.cons (v 0) (.cons (v 9) (.cons (v 10) .nil)))))
  let equation : F 11 := PaperFormula.instantiate (additionMagnitudeFormula sa sb sc)
    (.cons (v 5) (.cons (v 4) (.cons (v 3) (.cons (v 2) (.cons (v 1) (.cons (v 0)
      (.cons (v 9) (.cons (v 10) .nil))))))))
  exNat (exNat (exNat (exNat (exNat (exNat (bd_and first (bd_and second (bd_and total equation))))))))

/-- Rational addition on the existing tags, with natural addition and
multiplication as the last two free variables. -/
def rationalAdditionCodeFormula : F 5 :=
  bd_or (bd_or (signedAdditionCase false false false) (signedAdditionCase false false true))
    (bd_or (bd_or (signedAdditionCase false true false) (signedAdditionCase false true true))
      (bd_or (bd_or (signedAdditionCase true false false) (signedAdditionCase true false true))
        (bd_or (signedAdditionCase true true false) (signedAdditionCase true true true))))

private theorem magnitude_balance_equiv (sa sb sc : Bool) (a b c : ℕ) :
    magnitudeNum sa a + magnitudeNum sb b = magnitudeNum sc c ↔ magnitudeBalance sa sb sc a b c := by
  cases sa <;> cases sb <;> cases sc <;> simp [magnitudeNum,magnitudeBalance] <;> omega

private theorem magnitude_scale_right (s : Bool) (a b c : ℕ) :
    magnitudeNum s a * (b : ℤ) * (c : ℤ) = magnitudeNum s (a*b*c) := by
  cases s <;> simp [magnitudeNum,Nat.cast_mul]

private theorem magnitude_scale_left (s : Bool) (a b c : ℕ) :
    magnitudeNum s a * ((b : ℤ) * (c : ℤ)) = magnitudeNum s (a*b*c) := by
  rw [← mul_assoc,magnitude_scale_right]

private theorem rational_add_cross (p q r : ℚ) :
    p+q = r ↔ (p.num * (q.den : ℤ) + q.num * (p.den : ℤ)) * (r.den : ℤ) =
      r.num * ((p.den : ℤ) * (q.den : ℤ)) := by
  have hp : ((p.num : ℚ)/(p.den : ℚ)) = p := Rat.num_div_den p
  have hq : ((q.num : ℚ)/(q.den : ℚ)) = q := Rat.num_div_den q
  have hr : ((r.num : ℚ)/(r.den : ℚ)) = r := Rat.num_div_den r
  calc
    p+q = r ↔ ((p.num : ℚ)*(q.den : ℚ)+(q.num : ℚ)*(p.den : ℚ)) /
        ((p.den : ℚ)*(q.den : ℚ)) = (r.num : ℚ)/(r.den : ℚ) := by
      rw [mul_comm (q.num : ℚ) (p.den : ℚ), ← div_add_div _ _ (by positivity : (p.den : ℚ) ≠ 0) (by positivity : (q.den : ℚ) ≠ 0),hp,hq,hr]
    _ ↔ ((p.num : ℚ)*(q.den : ℚ)+(q.num : ℚ)*(p.den : ℚ))*(r.den : ℚ) =
        (r.num : ℚ)*((p.den : ℚ)*(q.den : ℚ)) :=
      div_eq_div_iff (by positivity) (by positivity)
    _ ↔ _ := by exact_mod_cast Iff.rfl

private theorem rat_add_magnitudes {p q r : ℚ} {na da nb db nc dc : ℕ} {sa sb sc : Bool}
    (hp : p.num = magnitudeNum sa na) (hq : q.num = magnitudeNum sb nb) (hr : r.num = magnitudeNum sc nc)
    (hdp : p.den = da) (hdq : q.den = db) (hdr : r.den = dc) :
    p+q = r ↔ magnitudeBalance sa sb sc (na*db*dc) (nb*da*dc) (nc*da*db) := by
  rw [rational_add_cross,hp,hq,hr,hdp,hdq,hdr,add_mul,
    magnitude_scale_right,magnitude_scale_right,magnitude_scale_left,magnitude_balance_equiv]

private def AdditionData (sa sb sc : Bool) (a b c : ℕ) : Prop :=
  ∃ na da nb db nc dc : ℕ, Rep sa a na da ∧ Rep sb b nb db ∧ Rep sc c nc dc ∧
    magnitudeBalance sa sb sc (na*db*dc) (nb*da*dc) (nc*da*db)

private theorem signedAdditionCase_checked (sa sb sc : Bool) (a b c : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b) (DVec.cons (bSet.of_nat c)
        (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))))
      (signedAdditionCase sa sb sc) DVec.nil = truth (AdditionData sa sb sc a b c) := by
  simp only [signedAdditionCase,exNat_realize,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,rationalTagRepresentation_checked,
    additionMagnitudeFormula_checked,truth_inf,truth_iSup,AdditionData,Rep]

theorem rationalAdditionCodeFormula_checked (a b c : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b) (DVec.cons (bSet.of_nat c)
        (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))))
      rationalAdditionCodeFormula DVec.nil =
      truth (∃ p q r : ℚ, a = Encodable.encode p ∧ b = Encodable.encode q ∧ c = Encodable.encode r ∧ p+q = r) := by
  simp only [rationalAdditionCodeFormula,boolean_realize_bounded_formula_or,signedAdditionCase_checked,truth_sup]
  congr 1
  apply propext
  have forward {sa sb sc : Bool} (h : AdditionData sa sb sc a b c) :
      ∃ p q r : ℚ, a = Encodable.encode p ∧ b = Encodable.encode q ∧ c = Encodable.encode r ∧ p+q = r := by
    obtain ⟨na,da,nb,db,nc,dc,hpa,hqb,hrc,hadd⟩ := h
    obtain ⟨p,hp,hpn,hpd⟩ := Rep.rat hpa
    obtain ⟨q,hq,hqn,hqd⟩ := Rep.rat hqb
    obtain ⟨r,hr,hrn,hrd⟩ := Rep.rat hrc
    exact ⟨p,q,r,hp,hq,hr,(rat_add_magnitudes hpn hqn hrn hpd hqd hrd).mpr hadd⟩
  constructor
  · rintro ((h | h) | ((h | h) | ((h | h) | (h | h)))) <;> exact forward h
  · rintro ⟨p,q,r,rfl,rfl,rfl,hadd⟩
    obtain ⟨sa,na,da,hpa,hpn,hpd⟩ := rep_rat p
    obtain ⟨sb,nb,db,hqb,hqn,hqd⟩ := rep_rat q
    obtain ⟨sc,nc,dc,hrc,hrn,hrd⟩ := rep_rat r
    have h := (rat_add_magnitudes hpn hqn hrn hpd hqd hrd).mp hadd
    have hData : AdditionData sa sb sc (Encodable.encode p) (Encodable.encode q) (Encodable.encode r) :=
      ⟨na,da,nb,db,nc,dc,hpa,hqb,hrc,h⟩
    cases sa <;> cases sb <;> cases sc <;> tauto

/-- The exact rational-addition lookup on three checked rational tags. -/
theorem rationalAdditionCodeFormula_tags (p q r : ℚ) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (modelRationalNameTag p) (.cons (modelRationalNameTag q) (.cons (modelRationalNameTag r)
        (.cons (addName B) (.cons (mulName B) .nil)))))
      rationalAdditionCodeFormula DVec.nil = truth (p+q = r) := by
  change boolean_realize_bounded_formula (S := V B)
    (.cons (bSet.of_nat (Encodable.encode p)) (.cons (bSet.of_nat (Encodable.encode q))
      (.cons (bSet.of_nat (Encodable.encode r)) (.cons (addName B) (.cons (mulName B) .nil)))))
    rationalAdditionCodeFormula DVec.nil = _
  rw [rationalAdditionCodeFormula_checked]
  congr 1
  apply propext
  constructor
  · rintro ⟨p',q',r',hp,hq,hr,h⟩
    rw [Encodable.encode_injective hp,Encodable.encode_injective hq,Encodable.encode_injective hr]
    exact h
  · intro h
    exact ⟨p,q,r,rfl,rfl,rfl,h⟩

#print axioms rationalAdditionCodeFormula_checked
#print axioms rationalAdditionCodeFormula_tags

end A4NaturalFormula
