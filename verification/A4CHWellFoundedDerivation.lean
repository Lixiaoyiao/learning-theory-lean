import A4GeneratedBorel

/-! Induction for a named dependency relation. The set of failed nodes is
constructed as an actual Boolean-valued subset of the node carrier. -/

open Fol Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Every nonempty named subset of nodes has a member with no predecessor
in that subset. A pair in the graph is ordered as child, parent. -/
def wellFoundedDependencyValue (nodes edges : bSet B) : B :=
  ⨅ bad : bSet B, (bad ⊆ᴮ nodes) ⟹ ((⨆ x : bSet B, x ∈ᴮ bad) ⟹
    (⨆ a : bSet B, (a ∈ᴮ bad) ⊓ ⨅ b : bSet B, (b ∈ᴮ bad) ⟹ (bSet.pair b a ∈ᴮ edges)ᶜ))

/-- The inductive assumption at the immediate predecessors of a node. -/
def dependencyAntecedent (nodes edges : bSet B) (P : bSet B → B) (a : bSet B) : B :=
  ⨅ b : bSet B, ((b ∈ᴮ nodes) ⊓ (bSet.pair b a ∈ᴮ edges)) ⟹ P b

private theorem force_contradiction {a p : B} (h : a ⊓ pᶜ ≤ ⊥) : a ≤ p := by
  rw [← compl_compl p,le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  exact h

theorem wellFoundedDependency_induction {Γ : B} {nodes edges : bSet B} (P : bSet B → B)
    (hExt : bSet.B_ext P) (hWF : Γ ≤ wellFoundedDependencyValue nodes edges)
    (hStep : ∀ a : bSet B, Γ ⊓ (a ∈ᴮ nodes) ⊓ dependencyAntecedent nodes edges P a ≤ P a) :
    Γ ≤ ⨅ a : bSet B, (a ∈ᴮ nodes) ⟹ P a := by
  let bad : bSet B := bSet.subset.mk (u := nodes) (fun i => (P (nodes.func i))ᶜ)
  have hBad (a : bSet B) : (a ∈ᴮ bad) = (a ∈ᴮ nodes) ⊓ (P a)ᶜ :=
    comprehension_mem_value nodes (fun a => (P a)ᶜ) (bSet.B_ext_neg (h := hExt)) a
  have hSub : (⊤ : B) ≤ bad ⊆ᴮ nodes := bSet.subset.mk_subset
  apply le_iInf
  intro a
  rw [← _root_.deduction]
  apply force_contradiction
  let Δ := (Γ ⊓ (a ∈ᴮ nodes)) ⊓ (P a)ᶜ
  have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
  have ha : Δ ≤ a ∈ᴮ bad := (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans_eq (hBad a).symm
  have hNonempty : Δ ≤ ⨆ x : bSet B, x ∈ᴮ bad := le_iSup_of_le a ha
  let least (x : bSet B) : B := ⨅ b : bSet B, (b ∈ᴮ bad) ⟹ (bSet.pair b x ∈ᴮ edges)ᶜ
  have hCase : Δ ≤ (bad ⊆ᴮ nodes) ⟹ ((⨆ x : bSet B, x ∈ᴮ bad) ⟹
      (⨆ x : bSet B, (x ∈ᴮ bad) ⊓ least x)) := hΓ.trans (hWF.trans (iInf_le _ bad))
  have hLeast : Δ ≤ ⨆ x : bSet B, (x ∈ᴮ bad) ⊓ least x :=
    (le_inf ((le_inf hCase (le_top.trans hSub)).trans bv_imp_elim) hNonempty).trans bv_imp_elim
  refine (le_inf le_rfl hLeast).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro x
  let Ξ := Δ ⊓ ((x ∈ᴮ bad) ⊓ least x)
  have hx : Ξ ≤ x ∈ᴮ bad := inf_le_right.trans inf_le_left
  have hxN : Ξ ≤ x ∈ᴮ nodes := hx.trans ((hBad x).le.trans inf_le_left)
  have hxBad : Ξ ≤ (P x)ᶜ := hx.trans ((hBad x).le.trans inf_le_right)
  have hChild : Ξ ≤ dependencyAntecedent nodes edges P x := by
    apply le_iInf
    intro b
    rw [← _root_.deduction]
    apply force_contradiction
    let Θ := (Ξ ⊓ ((b ∈ᴮ nodes) ⊓ (bSet.pair b x ∈ᴮ edges))) ⊓ (P b)ᶜ
    have hb : Θ ≤ b ∈ᴮ bad := (le_inf
      (inf_le_left.trans (inf_le_right.trans inf_le_left)) inf_le_right).trans_eq (hBad b).symm
    have he : Θ ≤ bSet.pair b x ∈ᴮ edges := inf_le_left.trans (inf_le_right.trans inf_le_right)
    have hAt : least x ≤ (b ∈ᴮ bad) ⟹ (bSet.pair b x ∈ᴮ edges)ᶜ :=
      iInf_le (fun b : bSet B => (b ∈ᴮ bad) ⟹ (bSet.pair b x ∈ᴮ edges)ᶜ) b
    have hCond : Θ ≤ (b ∈ᴮ bad) ⟹ (bSet.pair b x ∈ᴮ edges)ᶜ :=
      inf_le_left.trans (inf_le_left.trans ((inf_le_right.trans inf_le_right).trans hAt))
    exact bv_absurd _ he ((le_inf hCond hb).trans bv_imp_elim)
  have hxGood : Ξ ≤ P x := (le_inf (le_inf (inf_le_left.trans hΓ) hxN) hChild).trans (hStep x)
  exact bv_absurd _ hxGood hxBad

private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

/-- The inputs are the named node carrier and the child-parent relation. -/
def wellFoundedDependencyFormula : bounded_formula L_ZFC 2 :=
  bd_all (bd_imp (subset'' (v 0) (v 1)) (bd_imp
    (bd_ex (mem' (v 0) (v 1)))
    (bd_ex (bd_and (mem' (v 0) (v 1)) (bd_all (bd_imp (mem' (v 0) (v 2))
      (bd_not (mem' (pair' (v 0) (v 1)) (v 4)))))))))

theorem wellFoundedDependencyFormula_realize (nodes edges : V B) :
    boolean_realize_bounded_formula (DVec.cons nodes (DVec.cons edges DVec.nil))
      wellFoundedDependencyFormula DVec.nil = wellFoundedDependencyValue nodes edges := by
  simp only [wellFoundedDependencyFormula,wellFoundedDependencyValue,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_not,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula_subset',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,boolean_realize_bounded_formula,DVec.nth,
    V_forall,V_exists]

#print axioms wellFoundedDependency_induction
#print axioms wellFoundedDependencyFormula_realize

end A4CH
