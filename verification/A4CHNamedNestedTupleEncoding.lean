import A4CHNamedSplitIidStageFormula
import A4CHNamedTrainingCylinderFormula
import A4CHNamedSplitProductReadout

/-! Uniform first-order translation of finite function records into the
right-nested named tuples used by the split IID experiment. -/

open Fol Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev Tm (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : Tm n := bd_var i

theorem splitIid_checkedFiniteForall (r : ℕ) (P : bSet B → B) (hP : bSet.B_ext P) :
    (⨅ i : bSet B, (i ∈ᴮ bSet.of_nat r) ⟹ P i) = ⨅ j : Fin r, P (bSet.of_nat j.val) := by
  let K := bSet.check'' (fun j : Fin r => (bSet.of_nat j.val : bSet B))
  have hK (i : bSet B) : (i ∈ᴮ bSet.of_nat r) = (i ∈ᴮ K) := le_antisymm
    (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (checkedFin_eq_checkedNat r)) le_rfl)
    (bSet.mem_congr bSet.bv_refl (checkedFin_eq_checkedNat r) le_rfl)
  simp only [hK]
  rw [← bSet.bounded_forall (v := K) (ϕ := P) (h_congr := hP)]
  simp only [K,bSet.check''_bval,bSet.check''_func,top_imp]
  rfl

private def suffixStepAtFormula : F 3 :=
  bd_all (bd_all (bd_all (bd_imp
    (bd_and (mem' (pair' (v 3) (v 1)) (v 5))
      (bd_and (PaperFormula.instantiate A4NaturalFormula.natSuccFormula (.cons (v 3) (.cons (v 2) .nil)))
        (mem' (pair' (v 2) (v 0)) (v 4))))
    (mem' (pair' (v 3) (pair' (v 1) (v 0))) (v 4)))))

private def suffixStepFormula : F 3 :=
  bd_all (bd_imp (mem' (v 0) (v 3)) (PaperFormula.instantiate suffixStepAtFormula
    (.cons (v 0) (.cons (v 1) (.cons (v 2) .nil)))))

/-- Arguments are the nested tuple, its finite index, and its function
record. The auxiliary graph records the suffix at every index. -/
def nestedTupleEncodingFormula : F 3 :=
  bd_ex (bd_and (PaperFormula.instantiate is_func_f (.cons (v 0) .nil))
    (bd_and (mem' (pair' (v 2) ∅') (v 0))
      (bd_and (PaperFormula.instantiate suffixStepFormula (.cons (v 0) (.cons (v 3) (.cons (v 2) .nil))))
        (mem' (pair' ∅' (v 1)) (v 0)))))

private def suffixStepValue (r : ℕ) (G p : bSet B) : B :=
  ⨅ i : Fin r, ⨅ j : bSet B, ⨅ x : bSet B, ⨅ u : bSet B,
    ((bSet.pair (bSet.of_nat i.val) x ∈ᴮ p) ⊓
      ((j =ᴮ bSet.of_nat (i.val+1)) ⊓ (bSet.pair j u ∈ᴮ G))) ⟹
        (bSet.pair (bSet.of_nat i.val) (bSet.pair x u) ∈ᴮ G)

private theorem suffixStepFormula_realize (r : ℕ) (G p : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons G (.cons p (.cons (bSet.of_nat r) .nil)))
      suffixStepFormula .nil = suffixStepValue r G p := by
  simp only [suffixStepFormula,PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term,DVec.nth,V_forall]
  rw [splitIid_checkedFiniteForall r _
    (B_ext_left_realize_bounded_formula suffixStepAtFormula (.cons G (.cons p .nil)))]
  have hs (m : ℕ) : bSet.succ (bSet.of_nat m : bSet B) = bSet.of_nat (m+1) :=
    bSet.check_succ_eq_succ_check.symm
  simp only [suffixStepAtFormula,suffixStepValue,PaperFormula.realize_instantiate,DVec.map,
    A4NaturalFormula.natSuccFormula_realize,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term,DVec.nth,V_forall,hs]

private theorem nestedTupleEncodingFormula_value (r : ℕ) (z p : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons z (.cons (bSet.of_nat r) (.cons p .nil)))
      nestedTupleEncodingFormula .nil =
      ⨆ G : bSet B, bSet.is_func G ⊓ ((bSet.pair (bSet.of_nat r) ∅ ∈ᴮ G) ⊓
        (suffixStepValue r G p ⊓ (bSet.pair (bSet.of_nat 0) z ∈ᴮ G))) := by
  have h0 : (bSet.empty : bSet B) = bSet.of_nat 0 := bSet.check_empty_eq_empty.symm
  simp only [nestedTupleEncodingFormula,PaperFormula.realize_instantiate,DVec.map,
    suffixStepFormula_realize,realize_is_func_f,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term_emptyset',
    boolean_realize_bounded_term,DVec.nth,V_exists]
  exact iSup_congr fun G => by
    conv_lhs => arg 2; arg 2; arg 2; arg 1; arg 1; rw [h0]
    rfl

private def tupleSuffix : (r : ℕ) → (Fin r → bSet B) → ℕ → bSet B
  | r, a, 0 => atomicTupleName r a
  | 0, _, _+1 => ∅
  | r+1, a, i+1 => tupleSuffix r (a ∘ Fin.succ) i

private theorem tupleSuffix_first (r : ℕ) (a : Fin r → bSet B) :
    tupleSuffix r a 0 = atomicTupleName r a := by
  cases r <;> rfl

private theorem tupleSuffix_last (r : ℕ) (a : Fin r → bSet B) : tupleSuffix r a r = ∅ := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih (a ∘ Fin.succ)

private theorem tupleSuffix_step (r : ℕ) (a : Fin r → bSet B) (i : ℕ) (hi : i < r) :
    tupleSuffix r a i = bSet.pair (a ⟨i,hi⟩) (tupleSuffix r a (i+1)) := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    cases i with
    | zero => rw [tupleSuffix_first,show tupleSuffix (r+1) a (0+1) = tupleSuffix r (a ∘ Fin.succ) 0 from rfl,
        tupleSuffix_first]; rfl
    | succ k => exact ih (a ∘ Fin.succ) k (by omega)

private def tupleSuffixGraph (r : ℕ) (a : Fin r → bSet B) : bSet B :=
  bSet.check'' fun i : ℕ => bSet.pair (bSet.of_nat i) (tupleSuffix r a i)

private theorem tupleSuffixGraph_functional (r : ℕ) (a : Fin r → bSet B) :
    (⊤ : B) ≤ bSet.is_func (tupleSuffixGraph r a) := by
  apply namedGraph_functional
  intro i j
  by_cases h : i = j
  · subst j
    exact le_top.trans bSet.bv_refl
  · rw [bSet.of_nat_inj' h]
    exact bot_le

private theorem tupleSuffixGraph_row {Γ : B} (r : ℕ) (a : Fin r → bSet B) (i : ℕ) :
    Γ ≤ bSet.pair (bSet.of_nat i) (tupleSuffix r a i) ∈ᴮ tupleSuffixGraph r a := by
  rw [bSet.mem_unfold]
  exact le_iSup_of_le i (le_inf le_top bSet.bv_refl)

private theorem tupleSuffixGraph_step {Γ : B} (r : ℕ) (a : Fin r → bSet B) (p : bSet B)
    (hp : Γ ≤ p =ᴮ namedTrainingArrayGraph a) : Γ ≤ suffixStepValue r (tupleSuffixGraph r a) p := by
  apply le_iInf
  intro i
  apply le_iInf
  intro j
  apply le_iInf
  intro x
  apply le_iInf
  intro u
  rw [← _root_.deduction]
  let G := tupleSuffixGraph r a
  let D := Γ ⊓ ((bSet.pair (bSet.of_nat i.val) x ∈ᴮ p) ⊓
    ((j =ᴮ bSet.of_nat (i.val+1)) ⊓ (bSet.pair j u ∈ᴮ G)))
  have hx : D ≤ x =ᴮ a i := by
    rw [← namedTrainingArrayGraph_mem_pair a i]
    exact bSet.mem_congr bSet.bv_refl (inf_le_left.trans hp) (inf_le_right.trans inf_le_left)
  have hu : D ≤ u =ᴮ tupleSuffix r a (i.val+1) :=
    bSet.eq_of_is_func_of_eq (le_top.trans (tupleSuffixGraph_functional r a))
      (inf_le_right.trans (inf_le_right.trans inf_le_left))
      (inf_le_right.trans (inf_le_right.trans inf_le_right)) (tupleSuffixGraph_row r a (i.val+1))
  have he : D ≤ bSet.pair x u =ᴮ tupleSuffix r a i.val :=
    (bSet.pair_congr hx hu).trans_eq (congrArg (fun v => bSet.pair x u =ᴮ v) (tupleSuffix_step r a i.val i.isLt).symm)
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm he)) bSet.bv_refl
    (tupleSuffixGraph_row r a i.val)

private theorem suffixStepValue_rows {Γ : B} (r : ℕ) (a : Fin r → bSet B) (G p : bSet B)
    (hp : Γ ≤ p =ᴮ namedTrainingArrayGraph a)
    (h0 : Γ ≤ bSet.pair (bSet.of_nat r) ∅ ∈ᴮ G)
    (hs : Γ ≤ suffixStepValue r G p) :
    ∀ i : ℕ, i ≤ r → Γ ≤ bSet.pair (bSet.of_nat i) (tupleSuffix r a i) ∈ᴮ G := by
  have before (i : ℕ) (hir : i < r)
      (ih : Γ ≤ bSet.pair (bSet.of_nat (i+1)) (tupleSuffix r a (i+1)) ∈ᴮ G) :
      Γ ≤ bSet.pair (bSet.of_nat i) (tupleSuffix r a i) ∈ᴮ G := by
    let k : Fin r := ⟨i,hir⟩
    have hArg : Γ ≤ bSet.pair (bSet.of_nat i) (a k) ∈ᴮ p :=
      bSet.mem_congr bSet.bv_refl (bSet.bv_symm hp)
        (bSet.bv_refl.trans_eq (namedTrainingArrayGraph_mem_pair a k (a k)).symm)
    have hStep := hs.trans (iInf_le_of_le k (iInf_le_of_le (bSet.of_nat (i+1))
      (iInf_le_of_le (a k) (iInf_le _ (tupleSuffix r a (i+1))))))
    rw [tupleSuffix_step r a i hir]
    exact (le_inf hStep (le_inf hArg (le_inf bSet.bv_refl ih))).trans bv_imp_elim
  have go (k : ℕ) (hk : k ≤ r) : Γ ≤ bSet.pair (bSet.of_nat (r-k)) (tupleSuffix r a (r-k)) ∈ᴮ G := by
    induction k with
    | zero => simpa only [Nat.sub_zero,tupleSuffix_last] using h0
    | succ k ih =>
      have hi : r-(k+1) < r := by omega
      have he : r-(k+1)+1 = r-k := by omega
      exact before _ hi (by rw [he]; exact ih (by omega))
  intro i hi
  simpa only [show r-(r-i) = i by omega] using go (r-i) (by omega)

/-- Under an arbitrary Boolean condition where a finite function
names the coordinates, the first-order recurrence reads the exact tuple. -/
theorem nestedTupleEncodingFormula_realize_checked {Γ : B} (r : ℕ) (z p : bSet B)
    (a : Fin r → bSet B) (hp : Γ ≤ p =ᴮ namedTrainingArrayGraph a) :
    Γ ⊓ boolean_realize_bounded_formula (S := V B) (.cons z (.cons (bSet.of_nat r) (.cons p .nil)))
      nestedTupleEncodingFormula .nil = Γ ⊓ (z =ᴮ atomicTupleName r a) := by
  rw [nestedTupleEncodingFormula_value,inf_iSup_eq']
  apply le_antisymm
  · apply iSup_le
    intro G
    refine le_inf inf_le_left ?_
    let D := Γ ⊓ (bSet.is_func G ⊓ ((bSet.pair (bSet.of_nat r) ∅ ∈ᴮ G) ⊓
      (suffixStepValue r G p ⊓ (bSet.pair (bSet.of_nat 0) z ∈ᴮ G))))
    have h0 : D ≤ bSet.pair (bSet.of_nat 0) (atomicTupleName r a) ∈ᴮ G :=
      (suffixStepValue_rows r a G p (Γ := D) (inf_le_left.trans hp)
        (inf_le_right.trans (inf_le_right.trans inf_le_left))
        (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))) 0 (Nat.zero_le r)).trans_eq
          (congrArg (fun x => bSet.pair (bSet.of_nat 0) x ∈ᴮ G) (tupleSuffix_first r a))
    exact bSet.eq_of_is_func_of_eq (inf_le_right.trans inf_le_left) bSet.bv_refl
      (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))) h0
  · apply le_iSup_of_le (tupleSuffixGraph r a)
    refine le_inf inf_le_left (le_inf (le_top.trans (tupleSuffixGraph_functional r a)) (le_inf ?_
      (le_inf (inf_le_left.trans (tupleSuffixGraph_step r a p hp)) ?_)))
    · simpa only [← tupleSuffix_last r a] using (tupleSuffixGraph_row r a r)
    · exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm inf_le_right)) bSet.bv_refl
        ((tupleSuffixGraph_row r a 0).trans_eq (congrArg
          (fun x => bSet.pair (bSet.of_nat 0) x ∈ᴮ tupleSuffixGraph r a) (tupleSuffix_first r a)))

#print axioms nestedTupleEncodingFormula_realize_checked

end A4CH

