import A4FirstOrderRationalTags
import A4FirstOrderRationalOrder

/-! Exact ratios of natural mesh indices in the canonical rational
coding, including the zero-denominator convention used by Lean. -/

open Fol Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4NaturalFormula
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

open private exNat exNat_realize row natRow from A4FirstOrderNaturalAddition
open private truth truth_inf truth_iSup truth_imp from A4LearningCutFormula
open private addName mulName naturalOperation_truth natEQ_checked natZero_eq_empty
  truth_compl truth_sup from A4FirstOrderNaturalNumberCodes
open private magnitudeNum from A4FirstOrderRationalTags
open private Rep Rep.rat rep_rat from A4FirstOrderRationalOrder

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

private def crossRatioFormula : F 5 :=
  exNat (exNat (exNat (bd_and
    (PaperFormula.instantiate (rationalTagRepresentation false)
      (.cons (v 3) (.cons (v 2) (.cons (v 1) (.cons (v 6) (.cons (v 7) .nil))))))
    (bd_and (row (v 7) (v 4) (v 1) (v 0)) (row (v 7) (v 5) (v 2) (v 0))))))

private theorem crossRatioFormula_checked (c a b : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (bSet.of_nat c) (.cons (bSet.of_nat a) (.cons (bSet.of_nat b)
        (.cons (addName B) (.cons (mulName B) .nil))))) crossRatioFormula .nil =
      truth (∃ n d : ℕ, 0 < d ∧ n.Coprime d ∧ c = Nat.pair (Equiv.intEquivNat (Int.ofNat n)) d ∧
        a*d = b*n) := by
  simp only [crossRatioFormula,exNat_realize,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,
    rationalTagRepresentation_checked, row,boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair']
  change (⨆ n : ℕ, ⨆ d : ℕ, ⨆ t : ℕ,
    truth (0 < d ∧ n.Coprime d ∧ (false = true → 0 < n) ∧
      c = Nat.pair (Equiv.intEquivNat (magnitudeNum false n)) d) ⊓
        ((natRow a d t ∈ᴮ mulName B) ⊓ (natRow b n t ∈ᴮ mulName B))) = _
  simp only [magnitudeNum, Bool.false_eq_true,false_implies,true_and,naturalOperation_truth,truth_inf,truth_iSup]
  congr 1
  apply propext
  constructor
  · rintro ⟨n,d,t,⟨hd,hnd,hc⟩,rfl,he⟩
    exact ⟨n,d,hd,hnd,hc,he⟩
  · rintro ⟨n,d,hd,hnd,hc,he⟩
    exact ⟨n,d,a*d,⟨hd,hnd,hc⟩,rfl,he⟩

/-- Arguments are the rational code, numerator, denominator, and the
canonical natural addition and multiplication graphs. -/
def naturalRatioFormula : F 5 :=
  bd_or (bd_and (bd_equal (v 2) ∅')
      (PaperFormula.instantiate natSuccFormula (.cons ∅' (.cons (v 0) .nil))))
    (bd_and (bd_not (bd_equal (v 2) ∅')) crossRatioFormula)

private theorem zeroRatioCode : Encodable.encode (0 : ℚ) = 1 := rfl

private theorem naturalRatio_cross (a b : ℕ) (hb : b ≠ 0) (c : ℕ) :
    (∃ n d : ℕ, 0 < d ∧ n.Coprime d ∧ c = Nat.pair (Equiv.intEquivNat (Int.ofNat n)) d ∧
        a*d = b*n) ↔ c = Encodable.encode ((a : ℚ)/b) := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  constructor
  · rintro ⟨n,d,hd,hcop,hc,he⟩
    have ht : Rep false c n d := ⟨hd,hcop,by simp,by simpa only [magnitudeNum] using hc⟩
    obtain ⟨t,htc,htn,htden⟩ := Rep.rat ht
    have htd : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
    have htForm : t = (n : ℚ)/d := by
      calc
        t = (t.num : ℚ)/(t.den : ℚ) := (Rat.num_div_den t).symm
        _ = _ := by rw [htn,htden,magnitudeNum]; rfl
    have heq : (a : ℚ)/b = t := by
      rw [htForm,div_eq_div_iff hbq htd]
      exact_mod_cast (show a*d = n*b by simpa only [mul_comm] using he)
    exact htc.trans (congrArg Encodable.encode heq.symm)
  · intro hc
    let q : ℚ := (a : ℚ)/b
    have hnonneg : 0 ≤ q := by dsimp [q]; positivity
    have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hnonneg
    let n := q.num.toNat
    have hnn : (n : ℤ) = q.num := Int.toNat_of_nonneg hn
    have hcop : n.Coprime q.den := by
      have h : q.num.natAbs = n := by
        rw [← hnn]
        rfl
      simpa only [← h] using q.reduced
    refine ⟨n,q.den,Rat.pos q,hcop,?_,?_⟩
    · rw [hc]
      change Nat.pair (Equiv.intEquivNat q.num) q.den = _
      rw [← hnn]
      rfl
    · have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      have heq : (a : ℚ)/b = (n : ℚ)/q.den := by
        change q = (n : ℚ)/q.den
        calc
          q = (q.num : ℚ)/(q.den : ℚ) := (Rat.num_div_den q).symm
          _ = _ := by rw [← hnn]; rfl
      have he := (div_eq_div_iff hbq hden).mp heq
      exact_mod_cast (show (a : ℚ)*q.den = b*n by simpa only [mul_comm] using he)

set_option maxHeartbeats 900000 in
theorem naturalRatioFormula_checked (c a b : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (bSet.of_nat c) (.cons (bSet.of_nat a) (.cons (bSet.of_nat b)
        (.cons (addName B) (.cons (mulName B) .nil))))) naturalRatioFormula .nil =
      truth (c = Encodable.encode ((a : ℚ)/b)) := by
  simp only [naturalRatioFormula,boolean_realize_bounded_formula_or,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_not,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula,boolean_realize_bounded_term,boolean_realize_bounded_term_emptyset',
    DVec.nth,V_eq,natZero_eq_empty,natEQ_checked,crossRatioFormula_checked,natSuccFormula_checked,Nat.zero_add]
  have hOne : (if c = 1 then (⊤ : B) else ⊥) = truth (c = 1) := by
    by_cases h : c = 1 <;> simp [truth,h]
  rw [hOne,truth_compl,truth_inf,truth_inf,truth_sup]
  by_cases hb : b = 0
  · subst b
    simp [zeroRatioCode]
  · simp only [hb,false_and,not_false_eq_true,true_and,false_or,naturalRatio_cross a b hb]

#print axioms naturalRatioFormula_checked
end A4NaturalFormula
