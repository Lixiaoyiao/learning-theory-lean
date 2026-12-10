import A4CHNamedIidStageFormula
import A4CHNamedIidMeasureGraph
import A4CHNamedProductReferenceProbability

/-! The first-order rectangle mass rule reads the three actual
probability graphs and the specified nonnegative multiplication table. -/

open A4Borel A4BooleanReal Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i
private def look {n : ℕ} (g x y : T n) : F n := mem' (pair' x y) g

def namedRectangleMassValue (σ τ train test joint mul : bSet B) : B :=
  ⨅ U : bSet B, ⨅ W : bSet B, ⨅ R : bSet B, ⨅ p : bSet B, ⨅ q : bSet B, ⨅ r : bSet B,
    ((((U ∈ᴮ σ) ⊓ (W ∈ᴮ τ)) ⊓ (R =ᴮ bSet.prod U W)) ⊓
      (((bSet.pair U p ∈ᴮ train) ⊓ (bSet.pair W q ∈ᴮ test)) ⊓ (bSet.pair R r ∈ᴮ joint))) ⟹
      (bSet.pair (bSet.pair p q) r ∈ᴮ mul)

/-- The graph reads the prescribed product on every measurable
rectangle. The free arguments are joint, train and test mass graphs,
the train and test sigma families, and the multiplication table. -/
def namedRectangleMassFormula : F 6 :=
  bd_all (bd_all (bd_all (bd_all (bd_all (bd_all
    (bd_imp (bd_and
      (bd_and (bd_and (mem' (v 5) (v 9)) (mem' (v 4) (v 10)))
        (PaperFormula.instantiate productSpaceFormula (.cons (v 3) (.cons (v 5) (.cons (v 4) .nil)))))
      (bd_and (bd_and (look (v 7) (v 5) (v 2)) (look (v 8) (v 4) (v 1))) (look (v 6) (v 3) (v 0))))
      (look (v 11) (pair' (v 2) (v 1)) (v 0))))))))

theorem namedRectangleMassFormula_realize (σ τ train test joint mul : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons joint (.cons train (.cons test (.cons σ (.cons τ (.cons mul .nil))))))
      namedRectangleMassFormula .nil = namedRectangleMassValue σ τ train test joint mul := by
  simp only [namedRectangleMassFormula,namedRectangleMassValue,look,PaperFormula.realize_instantiate,
    DVec.map,productSpaceFormula_realize,boolean_realize_bounded_formula,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_forall]

/-- The arithmetic table recognizes multiplication of nonnegative
named cuts on its typed inputs. -/
structure NamedCutProductTable (G : B) (mul : bSet B) : Prop where
  sound : ∀ p q r : bSet B, G ⊓ (bSet.pair (bSet.pair p q) r ∈ᴮ mul) ≤ nonnegativeMulCut p q =ᴮ r
  complete : ∀ (D : B) (p q r : bSet B), D ≤ G → D ≤ p ∈ᴮ roundedCutCarrier B →
    D ≤ q ∈ᴮ roundedCutCarrier B → D ≤ nonnegativeMulCut p q =ᴮ r →
    D ≤ bSet.pair (bSet.pair p q) r ∈ᴮ mul

def namedProbabilityCutProductGraph (B : Type) [NontrivialCompleteBooleanAlgebra B] : bSet B :=
  let C := roundedCutCarrier B
  bSet.mk (C.type × C.type) (fun i => bSet.pair (bSet.pair (C.func i.1) (C.func i.2))
    (nonnegativeMulCut (C.func i.1) (C.func i.2))) (fun i => C.bval i.1 ⊓ C.bval i.2)

theorem namedProbabilityCutProductGraph_table (G : B) : NamedCutProductTable G (namedProbabilityCutProductGraph B) := by
  let C := roundedCutCarrier B
  constructor
  · intro p q r
    rw [namedProbabilityCutProductGraph,bSet.mem_unfold,inf_iSup_eq']
    apply iSup_le
    intro i
    let D := G ⊓ ((C.bval i.1 ⊓ C.bval i.2) ⊓
      (bSet.pair (bSet.pair p q) r =ᴮ bSet.pair (bSet.pair (C.func i.1) (C.func i.2))
        (nonnegativeMulCut (C.func i.1) (C.func i.2))))
    have he := bSet.pair_eq_pair_iff.mp (inf_le_right.trans inf_le_right :
      D ≤ bSet.pair (bSet.pair p q) r =ᴮ bSet.pair (bSet.pair (C.func i.1) (C.func i.2))
        (nonnegativeMulCut (C.func i.1) (C.func i.2)))
    have hh := bSet.pair_eq_pair_iff.mp he.1
    exact bSet.bv_trans (nonnegativeMulCut_congr_on hh.1 hh.2) (bSet.bv_symm he.2)
  · intro D p q r _ hp hq hr
    rw [bSet.mem_unfold] at hp hq
    refine (le_inf (le_inf le_rfl hp) hq).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro j
    rw [inf_iSup_eq',iSup_inf_eq']
    apply iSup_le
    intro i
    let Δ := (D ⊓ (C.bval i ⊓ (p =ᴮ C.func i))) ⊓ (C.bval j ⊓ (q =ᴮ C.func j))
    have hp' : Δ ≤ p =ᴮ C.func i := inf_le_left.trans (inf_le_right.trans inf_le_right)
    have hq' : Δ ≤ q =ᴮ C.func j := inf_le_right.trans inf_le_right
    have hr' : Δ ≤ r =ᴮ nonnegativeMulCut (C.func i) (C.func j) :=
      bSet.bv_trans (bSet.bv_symm (inf_le_left.trans (inf_le_left.trans hr))) (nonnegativeMulCut_congr_on hp' hq')
    rw [namedProbabilityCutProductGraph,bSet.mem_unfold]
    exact le_iSup_of_le (i,j) (le_inf (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
      (inf_le_right.trans inf_le_left)) (bSet.pair_congr (bSet.pair_congr hp' hq') hr'))

set_option maxHeartbeats 1700000 in
/-- The literal formula and the existing rectangle product law describe
the same masses for any readings of the actual functional graphs. -/
theorem namedRectangleMassValue_iff_law {G : B} {S X σ τ tg tn xg xn jg jn mul : bSet B}
    (train : NamedProbabilityCutReading G S σ tg tn)
    (test : NamedProbabilityCutReading G X τ xg xn)
    (joint : NamedProbabilityCutReading G (bSet.prod S X) (namedProductBorel S X σ τ) jg jn)
    (hT : G ≤ bSet.is_func tg) (hX : G ≤ bSet.is_func xg) (hJ : G ≤ bSet.is_func jg)
    (arith : NamedCutProductTable G mul) :
    (G ≤ namedRectangleMassValue σ τ tg xg jg mul) ↔ NamedRectangleProductLaw G σ τ train.mass test.mass joint.mass := by
  constructor
  · intro h U W
    let D := (G ⊓ (U ∈ᴮ σ)) ⊓ (W ∈ᴮ τ)
    let R := bSet.prod U W
    let p := train.mass U
    let q := test.mass W
    let r := joint.mass R
    have hG : D ≤ G := inf_le_left.trans inf_le_left
    have hU : D ≤ U ∈ᴮ σ := inf_le_left.trans inf_le_right
    have hW : D ≤ W ∈ᴮ τ := inf_le_right
    have hR := namedProductBorel_rectangle_measurable (hG.trans train.finite.sigma) (hG.trans test.finite.sigma) hU hW
    have hp : D ≤ bSet.pair U p ∈ᴮ tg := (le_inf hG hU).trans (train.lookup U)
    have hq : D ≤ bSet.pair W q ∈ᴮ xg := (le_inf hG hW).trans (test.lookup W)
    have hr : D ≤ bSet.pair R r ∈ᴮ jg := (le_inf hG hR).trans (joint.lookup R)
    have hRow := hG.trans (h.trans (iInf_le _ U) |>.trans (iInf_le _ W) |>.trans (iInf_le _ R) |>.trans
      (iInf_le _ p) |>.trans (iInf_le _ q) |>.trans (iInf_le _ r))
    exact bSet.bv_symm ((le_inf hG ((le_inf hRow (le_inf (le_inf (le_inf hU hW) bSet.bv_refl)
      (le_inf (le_inf hp hq) hr))).trans bv_imp_elim)).trans (arith.sound p q r))
  · intro law
    apply le_iInf
    intro U
    apply le_iInf
    intro W
    apply le_iInf
    intro R
    apply le_iInf
    intro p
    apply le_iInf
    intro q
    apply le_iInf
    intro r
    rw [← _root_.deduction]
    let D := G ⊓ (((((U ∈ᴮ σ) ⊓ (W ∈ᴮ τ)) ⊓ (R =ᴮ bSet.prod U W))) ⊓
      (((bSet.pair U p ∈ᴮ tg) ⊓ (bSet.pair W q ∈ᴮ xg)) ⊓ (bSet.pair R r ∈ᴮ jg)))
    have hG : D ≤ G := inf_le_left
    have hU : D ≤ U ∈ᴮ σ := inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
    have hW : D ≤ W ∈ᴮ τ := inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
    have he : D ≤ R =ᴮ bSet.prod U W := inf_le_right.trans (inf_le_left.trans inf_le_right)
    have hp : D ≤ bSet.pair U p ∈ᴮ tg := inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left))
    have hq : D ≤ bSet.pair W q ∈ᴮ xg := inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
    have hr : D ≤ bSet.pair (bSet.prod U W) r ∈ᴮ jg :=
      bSet.mem_congr (bSet.pair_congr he bSet.bv_refl) bSet.bv_refl
        (inf_le_right.trans (inf_le_right.trans inf_le_right))
    have hU' := le_inf hG hU
    have hW' := le_inf hG hW
    have hR := namedProductBorel_rectangle_measurable (hG.trans train.finite.sigma) (hG.trans test.finite.sigma) hU hW
    have hP := bSet.eq_of_is_func_of_eq (hG.trans hT) bSet.bv_refl hp (hU'.trans (train.lookup U))
    have hQ := bSet.eq_of_is_func_of_eq (hG.trans hX) bSet.bv_refl hq (hW'.trans (test.lookup W))
    have hR' := bSet.eq_of_is_func_of_eq (hG.trans hJ) bSet.bv_refl hr ((le_inf hG hR).trans (joint.lookup _))
    exact arith.complete D p q r hG
      (bSet.mem_congr (bSet.bv_symm hP) bSet.bv_refl (hU'.trans (train.finite.typed U)))
      (bSet.mem_congr (bSet.bv_symm hQ) bSet.bv_refl (hW'.trans (test.finite.typed W)))
      (bSet.bv_trans (nonnegativeMulCut_congr_on hP hQ)
        (bSet.bv_symm (bSet.bv_trans hR' ((le_inf hU' hW).trans (law U W)))))

theorem namedRectangleMassFormula_iff_law {G : B} {S X σ τ tg tn xg xn jg jn mul : bSet B}
    (train : NamedProbabilityCutReading G S σ tg tn)
    (test : NamedProbabilityCutReading G X τ xg xn)
    (joint : NamedProbabilityCutReading G (bSet.prod S X) (namedProductBorel S X σ τ) jg jn)
    (hT : G ≤ bSet.is_func tg) (hX : G ≤ bSet.is_func xg) (hJ : G ≤ bSet.is_func jg)
    (arith : NamedCutProductTable G mul) :
    (G ≤ boolean_realize_bounded_formula (S := V B)
      (.cons jg (.cons tg (.cons xg (.cons σ (.cons τ (.cons mul .nil)))))) namedRectangleMassFormula .nil) ↔
      NamedRectangleProductLaw G σ τ train.mass test.mass joint.mass := by
  rw [namedRectangleMassFormula_realize]
  exact namedRectangleMassValue_iff_law train test joint hT hX hJ arith

#print axioms namedRectangleMassFormula_iff_law
end A4CH
