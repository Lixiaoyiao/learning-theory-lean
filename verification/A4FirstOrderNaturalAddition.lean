import A4FirstOrderNaturalArithmetic

/-! First-order definitions of addition and multiplication on the checked
natural ordinals, with uniqueness on arbitrary Boolean conditions. -/

open Fol Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

private def allNat {n : ℕ} (f : F (n+1)) : F n :=
  bd_all (bd_imp (mem' (v 0) ω') f)

private def exNat {n : ℕ} (f : F (n+1)) : F n :=
  bd_ex (bd_and (mem' (v 0) ω') f)

private theorem allNat_realize {n : ℕ} (data : DVec (bSet B) n) (f : F (n+1)) :
    boolean_realize_bounded_formula (S := V B) data (allNat f) DVec.nil =
      ⨅ a : ℕ, boolean_realize_bounded_formula (S := V B) (DVec.cons (bSet.of_nat a) data) f DVec.nil := by
  simp only [allNat,boolean_realize_bounded_formula,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term,boolean_realize_bounded_term_omega',V_forall]
  exact A4CH.omega_indexed_forall _ (B_ext_left_realize_bounded_formula f data)

private theorem exNat_realize {n : ℕ} (data : DVec (bSet B) n) (f : F (n+1)) :
    boolean_realize_bounded_formula (S := V B) data (exNat f) DVec.nil =
      ⨆ a : ℕ, boolean_realize_bounded_formula (S := V B) (DVec.cons (bSet.of_nat a) data) f DVec.nil := by
  simp only [exNat,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term,boolean_realize_bounded_term_omega',V_exists]
  exact A4CH.omega_indexed_exists _ (B_ext_left_realize_bounded_formula f data)

private def row {n : ℕ} (G a b c : T n) : F n :=
  mem' (pair' (pair' a b) c) G

private def successor {n : ℕ} (a b : T n) : F n :=
  PaperFormula.instantiate natSuccFormula (DVec.cons a (DVec.cons b DVec.nil))

private abbrev natRow (a b c : ℕ) : bSet B :=
  bSet.pair (bSet.pair (bSet.of_nat a) (bSet.of_nat b)) (bSet.of_nat c)

private def tripleFormula : F 1 :=
  exNat (exNat (exNat (bd_equal (v 3) (pair' (pair' (v 2) (v 1)) (v 0)))))

private def operationSupportFormula : F 1 :=
  bd_all (bd_imp (mem' (v 0) (v 1))
    (PaperFormula.instantiate tripleFormula (DVec.cons (v 0) DVec.nil)))

private def operationShapeFormula : F 1 :=
  bd_and is_func_f operationSupportFormula

private def operationSupport (G : bSet B) : B :=
  ⨅ z : bSet B, (z ∈ᴮ G) ⟹ ⨆ a : ℕ, ⨆ b : ℕ, ⨆ c : ℕ, z =ᴮ natRow a b c

private theorem operationShapeFormula_realize (G : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons G DVec.nil) operationShapeFormula DVec.nil =
      bSet.is_func G ⊓ operationSupport G := by
  simp only [operationShapeFormula,operationSupportFormula,operationSupport,tripleFormula,
    boolean_realize_bounded_formula_and,realize_is_func_f,boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_mem',PaperFormula.realize_instantiate,DVec.map,exNat_realize,
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_eq,V_forall]

def modelNaturalOperation (B : Type) [NontrivialCompleteBooleanAlgebra B] (f : ℕ → ℕ → ℕ) : bSet B :=
  bSet.check'' (fun p : ℕ × ℕ => natRow (B := B) p.1 p.2 (f p.1 p.2))

private theorem modelNaturalOperation_row (f : ℕ → ℕ → ℕ) (a b c : ℕ) :
    ((natRow a b c : bSet B) ∈ᴮ modelNaturalOperation B f) = if c = f a b then ⊤ else ⊥ := by
  rw [bSet.mem_unfold]
  change (⨆ p : ℕ × ℕ, (⊤ : B) ⊓ (natRow a b c =ᴮ natRow p.1 p.2 (f p.1 p.2))) = _
  by_cases h : c = f a b
  · rw [if_pos h,h]
    exact le_antisymm le_top (le_iSup_of_le (a,b) (le_inf le_top bSet.bv_refl))
  · rw [if_neg h]
    apply le_antisymm (iSup_le fun p => ?_) bot_le
    have he := bSet.pair_eq_pair_iff.mp (show
      (⊤ : B) ⊓ (natRow a b c =ᴮ natRow p.1 p.2 (f p.1 p.2)) ≤ _ from inf_le_right)
    have hp := bSet.pair_eq_pair_iff.mp he.1
    by_cases ha : a = p.1
    · by_cases hb : b = p.2
      · exact he.2.trans_eq (bSet.of_nat_inj' (by simpa only [← ha,← hb] using h))
      · exact hp.2.trans_eq (bSet.of_nat_inj' hb)
    · exact hp.1.trans_eq (bSet.of_nat_inj' ha)

private theorem modelNaturalOperation_shape (f : ℕ → ℕ → ℕ) :
    (⊤ : B) ≤ bSet.is_func (modelNaturalOperation B f) ⊓ operationSupport (modelNaturalOperation B f) := by
  apply le_inf
  · apply A4CH.namedGraph_functional
    intro i j
    have he := bSet.pair_eq_pair_iff.mp (show
      ((bSet.pair (bSet.of_nat i.1) (bSet.of_nat i.2) : bSet B) =ᴮ
        bSet.pair (bSet.of_nat j.1) (bSet.of_nat j.2)) ≤ _ from le_rfl)
    by_cases h1 : i.1 = j.1
    · by_cases h2 : i.2 = j.2
      · rw [h1,h2]
        exact le_top.trans bSet.bv_refl
      · exact (he.2.trans_eq (bSet.of_nat_inj' h2)).trans bot_le
    · exact (he.1.trans_eq (bSet.of_nat_inj' h1)).trans bot_le
  · apply le_iInf
    intro z
    rw [← _root_.deduction,top_inf_eq,bSet.mem_unfold]
    change (⨆ p : ℕ × ℕ, (⊤ : B) ⊓ (z =ᴮ natRow p.1 p.2 (f p.1 p.2))) ≤ _
    exact iSup_le (fun p => le_iSup_of_le p.1 (le_iSup_of_le p.2 (le_iSup_of_le (f p.1 p.2) inf_le_right)))

private theorem naturalOperation_eq_of_rows {Γ : B} (G : bSet B) (f : ℕ → ℕ → ℕ)
    (hFunc : Γ ≤ bSet.is_func G) (hSupport : Γ ≤ operationSupport G)
    (hRows : ∀ a b : ℕ, Γ ≤ natRow a b (f a b) ∈ᴮ G) :
    Γ ≤ G =ᴮ modelNaturalOperation B f := by
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← _root_.deduction]
    have hz : Γ ⊓ (z ∈ᴮ G) ≤ ⨆ a : ℕ, ⨆ b : ℕ, ⨆ c : ℕ, z =ᴮ natRow a b c :=
      (le_inf (inf_le_left.trans (hSupport.trans (iInf_le _ z))) inf_le_right).trans bv_imp_elim
    refine (le_inf le_rfl hz).trans ?_
    simp only [inf_iSup_eq']
    apply iSup_le
    intro a
    apply iSup_le
    intro b
    apply iSup_le
    intro c
    let Δ := (Γ ⊓ (z ∈ᴮ G)) ⊓ (z =ᴮ natRow a b c)
    have hΔ : Δ ≤ Γ := inf_le_left.trans inf_le_left
    have hC : Δ ≤ natRow a b c ∈ᴮ G := bSet.mem_congr inf_le_right bSet.bv_refl (inf_le_left.trans inf_le_right)
    have hc : Δ ≤ (bSet.of_nat c : bSet B) =ᴮ bSet.of_nat (f a b) :=
      bSet.eq_of_is_func_of_eq (hΔ.trans hFunc) bSet.bv_refl hC (hΔ.trans (hRows a b))
    have hZ : Δ ≤ z =ᴮ natRow a b (f a b) := bSet.bv_trans inf_le_right (bSet.pair_congr bSet.bv_refl hc)
    have hMem : (⊤ : B) ≤ natRow a b (f a b) ∈ᴮ modelNaturalOperation B f := by
      rw [modelNaturalOperation_row,if_pos rfl]
    exact bSet.mem_congr (bSet.bv_symm hZ) bSet.bv_refl (le_top.trans hMem)
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← _root_.deduction,bSet.mem_unfold,inf_iSup_eq']
    change (⨆ p : ℕ × ℕ, Γ ⊓ ((⊤ : B) ⊓ (z =ᴮ natRow p.1 p.2 (f p.1 p.2)))) ≤ _
    apply iSup_le
    intro p
    exact bSet.mem_congr (bSet.bv_symm (inf_le_right.trans inf_le_right)) bSet.bv_refl
      (inf_le_left.trans (hRows p.1 p.2))

private def addBaseFormula : F 1 :=
  allNat (row (v 1) (v 0) ∅' (v 0))

private def addStepFormula : F 1 :=
  allNat (allNat (allNat (allNat (allNat
    (bd_imp (bd_and (row (v 5) (v 4) (v 3) (v 2))
      (bd_and (successor (v 3) (v 1)) (successor (v 2) (v 0))))
      (row (v 5) (v 4) (v 1) (v 0)))))))

/-- The unique, typed graph with the natural-addition zero and successor equations. -/
def natAddGraphFormula : F 1 :=
  bd_and operationShapeFormula (bd_and addBaseFormula addStepFormula)

private def addBase (G : bSet B) : B := ⨅ a : ℕ, natRow a 0 a ∈ᴮ G

private def addStep (G : bSet B) : B :=
  ⨅ a : ℕ, ⨅ b : ℕ, ⨅ c : ℕ, ⨅ k : ℕ, ⨅ w : ℕ, ((natRow a b c ∈ᴮ G) ⊓
    (((bSet.of_nat k : bSet B) =ᴮ bSet.of_nat (b+1)) ⊓ ((bSet.of_nat w : bSet B) =ᴮ bSet.of_nat (c+1)))) ⟹
      (natRow a k w ∈ᴮ G)

private theorem natAddGraphFormula_value (G : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons G DVec.nil) natAddGraphFormula DVec.nil =
      (bSet.is_func G ⊓ operationSupport G) ⊓ (addBase G ⊓ addStep G) := by
  have h0 : (bSet.empty : bSet B) = bSet.of_nat 0 := bSet.check_empty_eq_empty.symm
  have hs (m : ℕ) : bSet.succ (bSet.of_nat m : bSet B) = bSet.of_nat (m+1) :=
    bSet.check_succ_eq_succ_check.symm
  simp only [natAddGraphFormula,operationShapeFormula_realize,addBaseFormula,addStepFormula,addBase,addStep,
    allNat_realize,row,successor,PaperFormula.realize_instantiate,DVec.map,natSuccFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term_emptyset',boolean_realize_bounded_term,DVec.nth,
    h0,hs]

theorem natAddGraphFormula_realize (G : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons G DVec.nil) natAddGraphFormula DVec.nil =
      (G =ᴮ modelNaturalOperation B (· + ·)) := by
  rw [natAddGraphFormula_value]
  apply le_antisymm
  · apply naturalOperation_eq_of_rows G (· + ·) (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
    intro a b
    induction b with
    | zero =>
      exact (inf_le_right.trans inf_le_left).trans (iInf_le _ a)
    | succ b ih =>
      have hStep : (bSet.is_func G ⊓ operationSupport G) ⊓ (addBase G ⊓ addStep G) ≤ addStep G :=
        inf_le_right.trans inf_le_right
      have h := hStep.trans
        ((iInf_le _ a).trans ((iInf_le _ b).trans ((iInf_le _ (a+b)).trans ((iInf_le _ (b+1)).trans (iInf_le _ (a+b+1))))))
      exact (le_inf h (le_inf ih (le_inf (le_top.trans bSet.bv_refl) (le_top.trans bSet.bv_refl)))).trans bv_imp_elim
  · let H := modelNaturalOperation B (· + ·)
    let Δ : B := G =ᴮ H
    have hSat : (⊤ : B) ≤
        boolean_realize_bounded_formula (S := V B) (DVec.cons H DVec.nil) natAddGraphFormula DVec.nil := by
      rw [natAddGraphFormula_value]
      refine le_inf (modelNaturalOperation_shape _) (le_inf ?_ ?_)
      · apply le_iInf
        intro a
        rw [modelNaturalOperation_row,if_pos (Nat.add_zero a).symm]
      · apply le_iInf
        intro a
        apply le_iInf
        intro b
        apply le_iInf
        intro c
        apply le_iInf
        intro k
        apply le_iInf
        intro w
        rw [← _root_.deduction,top_inf_eq]
        by_cases hk : k = b+1
        · subst k
          by_cases hw : w = c+1
          · subst w
            by_cases hc : c = a+b
            · subst c
              have hOut : (⊤ : B) ≤ natRow a (b+1) (a+b+1) ∈ᴮ H := by
                rw [modelNaturalOperation_row,if_pos (Nat.add_assoc a b 1)]
              exact le_top.trans hOut
            · rw [modelNaturalOperation_row,if_neg hc,bot_inf_eq]
              exact bot_le
          · rw [bSet.of_nat_inj' hw,inf_bot_eq,inf_bot_eq]
            exact bot_le
        · rw [bSet.of_nat_inj' hk,bot_inf_eq,inf_bot_eq]
          exact bot_le
    have hSwitch := B_ext_left_realize_bounded_formula natAddGraphFormula DVec.nil H G
    rw [← natAddGraphFormula_value]
    exact (le_inf (bSet.bv_symm (le_refl Δ)) (le_top.trans hSat)).trans hSwitch

#print axioms natAddGraphFormula_realize

end A4NaturalFormula
