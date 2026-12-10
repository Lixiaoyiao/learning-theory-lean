import A4CHNamedReferenceGraph

/-! First-order graph conditions for a normalized finitely additive
probability. The real carrier, the numerical constants and the relation
of cut addition are explicit arithmetic arguments. -/

open A4Borel A4BooleanReal Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i
private def look {n : ℕ} (g x y : T n) : F n := mem' (pair' x y) g

def probabilityBinaryUnionValue (U V W : bSet B) : B :=
  ⨅ z : bSet B, biimp (z ∈ᴮ W) ((z ∈ᴮ U) ⊔ (z ∈ᴮ V))

def probabilityBinaryUnionFormula : F 3 :=
  bd_all (bd_biimp (mem' (v 0) (v 3)) (bd_or (mem' (v 0) (v 1)) (mem' (v 0) (v 2))))

theorem probabilityBinaryUnionFormula_realize (U C W : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons U (.cons C (.cons W .nil)))
      probabilityBinaryUnionFormula .nil = probabilityBinaryUnionValue U C W := by
  simp only [probabilityBinaryUnionFormula,probabilityBinaryUnionValue,bd_biimp,
    boolean_realize_bounded_formula,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term,
    DVec.nth,V_forall]

def probabilityDisjointFormula : F 2 :=
  bd_all (bd_not (bd_and (mem' (v 0) (v 1)) (mem' (v 0) (v 2))))

theorem probabilityDisjointFormula_realize (U C : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons U (.cons C .nil))
      probabilityDisjointFormula .nil = namedDisjointValue U C := by
  simp only [probabilityDisjointFormula,namedDisjointValue,boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_not,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term,DVec.nth,V_forall,imp,sup_bot_eq]

private theorem prod_membership_explicit (X Y z : bSet B) :
    (z ∈ᴮ bSet.prod X Y) = ⨆ x : bSet B, ⨆ y : bSet B,
      ((x ∈ᴮ X) ⊓ (y ∈ᴮ Y)) ⊓ (z =ᴮ bSet.pair x y) := by
  apply le_antisymm
  · obtain ⟨x,hx,y,hy,he⟩ := bSet.mem_prod_iff₂.mp (show (z ∈ᴮ bSet.prod X Y) ≤ _ from le_rfl)
    exact le_iSup_of_le x (le_iSup_of_le y (le_inf (le_inf hx hy) he))
  · exact iSup_le fun x => iSup_le fun y =>
      bSet.mem_congr (bSet.bv_symm inf_le_right) bSet.bv_refl
        (bSet.prod_mem (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right))

/-- A total function whose graph also has no extraneous values. -/
def probabilityTypedGraphFormula : F 3 :=
  bd_and is_func'_f (bd_all (bd_imp (mem' (v 0) (v 1))
    (bd_ex (bd_ex (bd_and (bd_and (mem' (v 1) (v 5)) (mem' (v 0) (v 4)))
      (bd_equal (v 2) (pair' (v 1) (v 0))))))))

theorem probabilityTypedGraphFormula_realize (X Y g : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons g (.cons Y (.cons X .nil)))
      probabilityTypedGraphFormula .nil = bSet.is_function X Y g := by
  simp only [probabilityTypedGraphFormula,boolean_realize_bounded_formula_and,realize_is_func'_f,
    boolean_realize_bounded_formula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_forall,V_exists,V_eq,
    bSet.is_function,bSet.subset_unfold',prod_membership_explicit]

/-- Free arguments: graph, measurable family, carrier, real cuts,
zero cut, unit cut, null family and addition triples. -/
def namedProbabilityFiniteFormula : F 8 :=
  let sig := PaperFormula.instantiate sigmaFamilyFormula (.cons (v 1) (.cons (v 2) .nil))
  let funLaw := PaperFormula.instantiate probabilityTypedGraphFormula
    (.cons (v 0) (.cons (v 3) (.cons (v 1) .nil)))
  let bounds := bd_all (bd_all (bd_imp (look (v 2) (v 1) (v 0))
    (bd_and (subset'' (v 6) (v 0)) (subset'' (v 0) (v 7)))))
  let add := bd_all (bd_all (bd_all (bd_all (bd_all (bd_all
    (bd_imp (bd_and
      (bd_and (PaperFormula.instantiate probabilityDisjointFormula (.cons (v 5) (.cons (v 4) .nil)))
        (PaperFormula.instantiate probabilityBinaryUnionFormula (.cons (v 5) (.cons (v 4) (.cons (v 3) .nil)))))
      (bd_and (bd_and (look (v 6) (v 5) (v 2)) (look (v 6) (v 4) (v 1)))
        (look (v 6) (v 3) (v 0))))
      (look (v 13) (pair' (v 2) (v 1)) (v 0))))))))
  let nulls := bd_all (bd_all (bd_imp (look (v 2) (v 1) (v 0))
    (bd_biimp (mem' (v 1) (v 8)) (bd_equal (v 0) (v 6)))))
  bd_and (bd_and (bd_and (bd_and (bd_and (bd_and (bd_and sig funLaw)
    (mem' (v 2) (v 1))) (look (v 0) ∅' (v 4))) (look (v 0) (v 2) (v 5))) bounds) add) nulls

def namedProbabilityFiniteValue (X σ graph real zero one nulls add : bSet B) : B :=
  let bounds := ⨅ U : bSet B, ⨅ p : bSet B, (bSet.pair U p ∈ᴮ graph) ⟹ ((zero ⊆ᴮ p) ⊓ (p ⊆ᴮ one))
  let additive := ⨅ U : bSet B, ⨅ V : bSet B, ⨅ W : bSet B, ⨅ p : bSet B, ⨅ q : bSet B, ⨅ r : bSet B,
      ((namedDisjointValue U V ⊓ probabilityBinaryUnionValue U V W) ⊓
      (((bSet.pair U p ∈ᴮ graph) ⊓ (bSet.pair V q ∈ᴮ graph)) ⊓ (bSet.pair W r ∈ᴮ graph))) ⟹
      (bSet.pair (bSet.pair p q) r ∈ᴮ add)
  let zeroLaw := ⨅ U : bSet B, ⨅ p : bSet B, (bSet.pair U p ∈ᴮ graph) ⟹ biimp (U ∈ᴮ nulls) (p =ᴮ zero)
  ((((((sigmaFamilyValue X σ ⊓ bSet.is_function σ real graph) ⊓ (X ∈ᴮ σ)) ⊓
    (bSet.pair ∅ zero ∈ᴮ graph)) ⊓ (bSet.pair X one ∈ᴮ graph)) ⊓ bounds) ⊓ additive) ⊓ zeroLaw

set_option maxHeartbeats 1000000 in
theorem namedProbabilityFiniteFormula_realize (X σ graph real zero one nulls add : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons graph (.cons σ (.cons X (.cons real (.cons zero (.cons one (.cons nulls (.cons add .nil))))))))
      namedProbabilityFiniteFormula .nil = namedProbabilityFiniteValue X σ graph real zero one nulls add := by
  simp only [namedProbabilityFiniteFormula,namedProbabilityFiniteValue,look,bd_biimp,
    PaperFormula.realize_instantiate,DVec.map,realize_sigmaFamilyFormula,probabilityTypedGraphFormula_realize,
    probabilityBinaryUnionFormula_realize,probabilityDisjointFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula_subset',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term_emptyset',boolean_realize_bounded_term,
    boolean_realize_bounded_formula,DVec.nth,V_forall,V_eq]
  rfl

/-- The countably additive part is supplied separately by continuity from below. -/
structure NamedFiniteProbabilityCutGraph (G : B) (X σ graph nulls : bSet B) : Prop where
  sigma : G ≤ sigmaFamilyValue X σ
  function : G ≤ bSet.is_function σ (roundedCutCarrier B) graph
  ambient : G ≤ X ∈ᴮ σ
  zero : G ≤ bSet.pair ∅ (checkedCut 0) ∈ᴮ graph
  one : G ≤ bSet.pair X (checkedCut 1) ∈ᴮ graph
  bounds : ∀ U p : bSet B, G ⊓ (bSet.pair U p ∈ᴮ graph) ≤
    (checkedCut 0 ⊆ᴮ p) ⊓ (p ⊆ᴮ checkedCut 1)
  disjointAdd : ∀ (D : B) (U V p q r : bSet B), D ≤ G → D ≤ namedDisjointValue U V →
    D ≤ bSet.pair U p ∈ᴮ graph → D ≤ bSet.pair V q ∈ᴮ graph → D ≤ bSet.pair (namedUnion₂ U V) r ∈ᴮ graph →
    D ≤ addCut p q =ᴮ r
  null_iff : ∀ U p : bSet B, G ⊓ (bSet.pair U p ∈ᴮ graph) ≤
    bihimp (U ∈ᴮ nulls) (p =ᴮ checkedCut 0)

/-- Soundness of the supplied model relation for addition of named cuts.
Typing and the zero and unit values are separate named arguments. -/
def NamedCutAdditionSound (G : B) (add : bSet B) : Prop :=
  ∀ p q r : bSet B, G ⊓ (bSet.pair (bSet.pair p q) r ∈ᴮ add) ≤ addCut p q =ᴮ r

theorem namedFiniteProbabilityCutGraph_of_value {G : B} {X σ graph nulls add : bSet B}
    (h : G ≤ namedProbabilityFiniteValue X σ graph (roundedCutCarrier B) (checkedCut 0) (checkedCut 1) nulls add)
    (hAdd : NamedCutAdditionSound G add) :
    NamedFiniteProbabilityCutGraph G X σ graph nulls := by
  have hFin := h.trans inf_le_left
  have hBound := hFin.trans (inf_le_left.trans inf_le_right)
  have hInd := hFin.trans (inf_le_left.trans inf_le_left)
  have hStart := hInd.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
  refine ⟨hStart.trans inf_le_left,hStart.trans inf_le_right,
    hInd.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)),
    hInd.trans (inf_le_left.trans inf_le_right),hInd.trans inf_le_right,?_,?_,?_⟩
  · intro U p
    exact (le_inf (inf_le_left.trans (hBound.trans (iInf_le _ U) |>.trans (iInf_le _ p))) inf_le_right).trans bv_imp_elim
  · intro D U V p q r hDG hDis hp hq hr
    have hU : D ≤ probabilityBinaryUnionValue U V (namedUnion₂ U V) := by
      apply le_iInf
      intro z
      rw [namedUnion₂_mem]
      simp only [_root_.biimp,ba_imp_self,inf_idem]
      exact le_top
    have hh := (hDG.trans (hFin.trans inf_le_right)).trans
      (iInf_le _ U) |>.trans (iInf_le _ V) |>.trans (iInf_le _ (namedUnion₂ U V)) |>.trans
        (iInf_le _ p) |>.trans (iInf_le _ q) |>.trans (iInf_le _ r)
    exact (le_inf hDG ((le_inf hh (le_inf (le_inf hDis hU) (le_inf (le_inf hp hq) hr))).trans bv_imp_elim)).trans
      (hAdd p q r)
  · intro U p
    have hz := (le_inf (inf_le_left.trans ((h.trans inf_le_right).trans (iInf_le _ U) |>.trans (iInf_le _ p)))
      inf_le_right).trans bv_imp_elim
    exact le_bihimp_iff.mpr ⟨deduction.mpr (hz.trans biimp_mp),deduction.mpr (hz.trans biimp_mpr)⟩

#print axioms namedProbabilityFiniteFormula_realize
#print axioms namedFiniteProbabilityCutGraph_of_value
end A4CH
