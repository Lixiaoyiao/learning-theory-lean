import A4FirstOrderRationalAddition
import A4RiskSeriesRepeatArithmetic

/-! First-order Dedekind addition. Membership in the sum is witnessed
by rational lower bits whose rational sum is strictly larger. -/

open Fol Lattice A4BooleanReal
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private truth truth_inf truth_iSup from A4LearningCutFormula
open private exRat exRat_realize from A4RiskSeriesRepeatArithmetic
open private addName mulName from A4FirstOrderNaturalNumberCodes
open private forall_iff_mem_eq from A4FirstOrderNaturalArithmetic

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

theorem rationalLTCodeFormula_tags (p q : ℚ) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (modelRationalNameTag p) (.cons (modelRationalNameTag q)
        (.cons (addName B) (.cons (mulName B) .nil))))
      rationalLTCodeFormula DVec.nil = truth (p < q) := by
  change boolean_realize_bounded_formula (S := V B)
    (.cons (bSet.of_nat (Encodable.encode p)) (.cons (bSet.of_nat (Encodable.encode q))
      (.cons (addName B) (.cons (mulName B) .nil))))
    rationalLTCodeFormula DVec.nil = _
  rw [rationalLTCodeFormula_checked]
  congr 1
  apply propext
  constructor
  · rintro ⟨p',q',hp,hq,h⟩
    rw [Encodable.encode_injective hp,Encodable.encode_injective hq]
    exact h
  · intro h
    exact ⟨p,q,rfl,rfl,h⟩

private def sumLowerBitFormula : F 6 :=
  let add : F 9 := PaperFormula.instantiate rationalAdditionCodeFormula
    (.cons (v 2) (.cons (v 1) (.cons (v 0) (.cons (v 7) (.cons (v 8) .nil)))))
  let below : F 9 := PaperFormula.instantiate rationalLTCodeFormula
    (.cons (v 3) (.cons (v 0) (.cons (v 7) (.cons (v 8) .nil))))
  exRat (v 3) (exRat (v 4) (exRat (v 5)
    (bd_and (mem' (v 2) (v 4)) (bd_and (mem' (v 1) (v 5)) (bd_and add below)))))

private theorem sumLowerBitWitness (a b q : ℚ) :
    (⨆ s : ℚ, (truth (a+b = s) : B) ⊓ truth (q < s)) = truth (q < a+b) := by
  simp only [truth_inf,truth_iSup]
  congr 1
  exact propext ⟨fun ⟨s,h,hs⟩ => h.symm ▸ hs,fun h => ⟨a+b,rfl,h⟩⟩

private theorem sumLowerBitFormula_realize (q : ℚ) (C D : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (modelRationalNameTag q) (.cons C (.cons D (.cons (modelRationalNameCarrier B)
        (.cons (addName B) (.cons (mulName B) .nil))))))
      sumLowerBitFormula DVec.nil = (rationalTag q ∈ᴮ addCut C D) := by
  simp only [sumLowerBitFormula,exRat_realize,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_term,DVec.nth,rationalAdditionCodeFormula_tags,rationalLTCodeFormula_tags]
  rw [addCut_mem]
  have h (a b : ℚ) :
      (⨆ s : ℚ, (rationalTag a ∈ᴮ C) ⊓ ((rationalTag b ∈ᴮ D) ⊓
        (truth (a+b = s) ⊓ truth (q < s)))) =
      (rationalTag a ∈ᴮ C) ⊓ ((rationalTag b ∈ᴮ D) ⊓ truth (q < a+b)) := by
    rw [← inf_iSup_eq',← inf_iSup_eq',sumLowerBitWitness]
  calc
    _ = (⨆ a : ℚ, ⨆ b : ℚ, (rationalTag a ∈ᴮ C) ⊓ ((rationalTag b ∈ᴮ D) ⊓ truth (q < a+b))) :=
      iSup_congr fun a => iSup_congr fun b => h a b
    _ = _ := by
      apply le_antisymm
      · apply iSup_le
        intro a
        apply iSup_le
        intro b
        by_cases hq : q < a+b
        · rw [truth,if_pos hq,inf_top_eq]
          exact le_iSup_of_le ⟨(a,b),hq⟩ le_rfl
        · rw [truth,if_neg hq,inf_bot_eq,inf_bot_eq]
          exact bot_le
      · apply iSup_le
        rintro ⟨⟨a,b⟩,hq⟩
        apply le_iSup_of_le a
        apply le_iSup_of_le b
        rw [truth,if_pos hq,inf_top_eq]

private def sumMemberFormula : F 6 :=
  let lower : F 7 := PaperFormula.instantiate sumLowerBitFormula
    (.cons (v 0) (.cons (v 2) (.cons (v 3) (.cons (v 4) (.cons (v 5) (.cons (v 6) .nil))))))
  exRat (v 3) (bd_and (bd_equal (v 1) (v 0)) lower)

private theorem sumMemberFormula_realize (z C D : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons z (.cons C (.cons D (.cons (modelRationalNameCarrier B)
        (.cons (addName B) (.cons (mulName B) .nil))))))
      sumMemberFormula DVec.nil = (z ∈ᴮ addCut C D) := by
  simp only [sumMemberFormula,exRat_realize,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_formula,
    boolean_realize_bounded_term,DVec.nth,V_eq,sumLowerBitFormula_realize]
  conv_rhs => rw [bSet.mem_unfold]
  let w (q : ℚ) := ⨆ ab : {ab : ℚ × ℚ // q < ab.1 + ab.2},
    (rationalTag ab.val.1 ∈ᴮ C) ⊓ (rationalTag ab.val.2 ∈ᴮ D)
  change (⨆ q : ℚ, (z =ᴮ rationalTag q) ⊓ (rationalTag q ∈ᴮ addCut C D)) =
    ⨆ q : ℚ, w q ⊓ (z =ᴮ rationalTag q)
  exact iSup_congr fun q => by rw [addCut_mem,inf_comm]

private def sumWithRationalsFormula : F 6 :=
  bd_all (bd_biimp (mem' (v 0) (v 6))
    (PaperFormula.instantiate sumMemberFormula
      (.cons (v 0) (.cons (v 4) (.cons (v 5) (.cons (v 1) (.cons (v 3) (.cons (v 2) .nil))))))))

private theorem sumWithRationalsFormula_realize (C D E : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (modelRationalNameCarrier B) (.cons (mulName B) (.cons (addName B)
        (.cons C (.cons D (.cons E .nil))))))
      sumWithRationalsFormula DVec.nil = (E =ᴮ addCut C D) := by
  simp only [sumWithRationalsFormula,bd_biimp,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term,DVec.nth,V_forall,sumMemberFormula_realize]
  exact forall_iff_mem_eq _ _

private def sumWithArithmeticFormula : F 5 :=
  bd_ex (bd_and
    (PaperFormula.instantiate rationalCarrierFormula (.cons (v 0) (.cons (v 2) (.cons (v 1) .nil))))
    sumWithRationalsFormula)

/-- The third cut is the sum of the first two. All rational and natural
arithmetic witnesses are bound by their internal definitions. -/
def dedekindAdditionFormula : F 3 := bindNaturalSemiring sumWithArithmeticFormula

/-- The first-order sum specifies a unique cut on all Boolean conditions,
including conditions with no ground real reading for either operand. -/
theorem dedekindAdditionFormula_realize (C D E : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons C (.cons D (.cons E .nil)))
      dedekindAdditionFormula DVec.nil = (E =ᴮ addCut C D) := by
  change boolean_realize_bounded_formula (S := V B) (.cons C (.cons D (.cons E .nil)))
    (bindNaturalSemiring sumWithArithmeticFormula) DVec.nil = _
  rw [bindNaturalSemiring_realize]
  let data := DVec.cons (mulName B) (.cons (addName B) (.cons C (.cons D (.cons E .nil))))
  have he := B_ext_left_realize_bounded_formula sumWithRationalsFormula data
  simp only [sumWithArithmeticFormula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,rationalCarrierFormula_realize,V_exists]
  rw [← sumWithRationalsFormula_realize]
  exact le_antisymm (iSup_le fun Q => he Q (modelRationalNameCarrier B))
    (le_iSup_of_le (modelRationalNameCarrier B) (le_inf (le_top.trans bSet.bv_refl) le_rfl))

#print axioms dedekindAdditionFormula_realize

end A4NaturalFormula
