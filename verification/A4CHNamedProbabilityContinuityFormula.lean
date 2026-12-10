import A4CHNamedCountableProductBorel
import A4CHNamedMeasureContinuity

/-! A finite first-order continuity-from-below condition for a probability
graph. It quantifies over the model's own increasing omega sequences. -/

open A4Borel A4CodedNull A4BooleanReal Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i
private def look {n : ℕ} (g x y : T n) : F n := mem' (pair' x y) g

def namedIncreasingSequenceValue (f : bSet B) : B :=
  ⨅ i : bSet B, ⨅ j : bSet B, ⨅ U : bSet B, ⨅ W : bSet B,
    (((i ∈ᴮ bSet.omega) ⊓ (j ∈ᴮ bSet.omega)) ⊓ (i ∈ᴮ j)) ⊓
      ((bSet.pair i U ∈ᴮ f) ⊓ (bSet.pair j W ∈ᴮ f)) ⟹ (U ⊆ᴮ W)

def namedIncreasingSequenceFormula : F 1 :=
  bd_all (bd_all (bd_all (bd_all (bd_imp
    (bd_and (bd_and (bd_and (mem' (v 3) ω') (mem' (v 2) ω')) (mem' (v 3) (v 2)))
      (bd_and (look (v 4) (v 3) (v 1)) (look (v 4) (v 2) (v 0))))
    (subset'' (v 1) (v 0))))))

theorem namedIncreasingSequenceFormula_realize (f : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons f .nil)
      namedIncreasingSequenceFormula .nil = namedIncreasingSequenceValue f := by
  simp only [namedIncreasingSequenceFormula,namedIncreasingSequenceValue,look,boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula_subset',
    boolean_realize_bounded_term,boolean_realize_bounded_term_omega',boolean_realize_bounded_term_pair',DVec.nth,V_forall]

def namedSequenceMassMemberValue (σ graph f z : bSet B) : B :=
  ⨆ i : bSet B, (i ∈ᴮ bSet.omega) ⊓ ⨆ U : bSet B, ⨆ p : bSet B,
    (((U ∈ᴮ σ) ⊓ (bSet.pair i U ∈ᴮ f)) ⊓ (bSet.pair U p ∈ᴮ graph)) ⊓ (z ∈ᴮ p)

/-- Free arguments: cut member, sequence, mass graph and measurable family. -/
def namedSequenceMassMemberFormula : F 4 :=
  bd_ex (bd_and (mem' (v 0) ω') (bd_ex (bd_ex (bd_and
    (bd_and (bd_and (mem' (v 1) (v 6)) (look (v 4) (v 2) (v 1))) (look (v 5) (v 1) (v 0)))
    (mem' (v 3) (v 0))))))

theorem namedSequenceMassMemberFormula_realize (σ graph f z : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons z (.cons f (.cons graph (.cons σ .nil))))
      namedSequenceMassMemberFormula .nil = namedSequenceMassMemberValue σ graph f z := by
  simp only [namedSequenceMassMemberFormula,namedSequenceMassMemberValue,look,
    boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term,boolean_realize_bounded_term_omega',boolean_realize_bounded_term_pair',DVec.nth,V_exists]

def namedProbabilityContinuityValue (σ graph : bSet B) : B :=
  ⨅ f : bSet B, ⨅ U : bSet B, ⨅ p : bSet B,
    ((bSet.is_func' bSet.omega σ f ⊓ seqUnionValue σ f U) ⊓
      (namedIncreasingSequenceValue f ⊓ (bSet.pair U p ∈ᴮ graph))) ⟹
      (⨅ z : bSet B, biimp (z ∈ᴮ p) (namedSequenceMassMemberValue σ graph f z))

/-- Every actual increasing measurable sequence's union has the union
of the sequence's lower cuts as its mass. A probability additivity
condition needs no extra set-operation or real-arithmetic graph. -/
def namedProbabilityContinuityFormula : F 2 :=
  bd_all (bd_all (bd_all (bd_imp
    (bd_and
      (bd_and (PaperFormula.instantiate is_func'_f (.cons (v 2) (.cons (v 4) (.cons ω' .nil))))
        (PaperFormula.instantiate seqUnionFormula (.cons (v 1) (.cons (v 2) (.cons (v 4) .nil)))))
      (bd_and (PaperFormula.instantiate namedIncreasingSequenceFormula (.cons (v 2) .nil))
        (look (v 3) (v 1) (v 0))))
    (bd_all (bd_biimp (mem' (v 0) (v 1))
      (PaperFormula.instantiate namedSequenceMassMemberFormula (.cons (v 0) (.cons (v 3) (.cons (v 4) (.cons (v 5) .nil))))))))))

theorem namedProbabilityContinuityFormula_realize (σ graph : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons graph (.cons σ .nil))
      namedProbabilityContinuityFormula .nil = namedProbabilityContinuityValue σ graph := by
  simp only [namedProbabilityContinuityFormula,namedProbabilityContinuityValue,look,bd_biimp,
    PaperFormula.realize_instantiate,DVec.map,realize_is_func'_f,realize_seqUnionFormula,
    namedIncreasingSequenceFormula_realize,namedSequenceMassMemberFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term,boolean_realize_bounded_term_omega',boolean_realize_bounded_term_pair',DVec.nth,V_forall]

theorem namedNaturalSequence_typed {D : B} {σ : bSet B} (A : ℕ → bSet B)
    (hA : ∀ i, D ≤ A i ∈ᴮ σ) : D ≤ bSet.is_func' bSet.omega σ (namedNaturalSequence A) := by
  refine le_inf (le_top.trans (namedNaturalSequence_functional A)) ?_
  let P (i : bSet B) : B := ⨆ U : bSet B, (U ∈ᴮ σ) ⊓ (bSet.pair i U ∈ᴮ namedNaturalSequence A)
  change D ≤ ⨅ i : bSet B, (i ∈ᴮ bSet.omega) ⟹ P i
  rw [omega_indexed_forall P (bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_left))]
  exact le_iInf fun i => le_iSup_of_le (A i) (le_inf (hA i) (le_top.trans (namedNaturalSequence_pair A i)))

private theorem namedNaturalIndex_cases (i : bSet B) :
    (i ∈ᴮ bSet.omega) ≤ ⨆ n : ℕ, i =ᴮ bSet.of_nat n := by
  rw [← omega_indexed_exists (fun j => i =ᴮ j) bSet.B_ext_bv_eq_right]
  exact le_iSup_of_le i (le_inf le_rfl bSet.bv_refl)

private theorem namedSequenceIndex_cases {D : B} {f i U : bSet B} (A : ℕ → bSet B)
    (hFun : D ≤ bSet.is_func f) (hi : D ≤ i ∈ᴮ bSet.omega) (hIU : D ≤ bSet.pair i U ∈ᴮ f)
    (hA : ∀ n, D ≤ bSet.pair (bSet.of_nat n) (A n) ∈ᴮ f) :
    D ≤ ⨆ n : ℕ, (i =ᴮ bSet.of_nat n) ⊓ (U =ᴮ A n) := by
  refine (le_inf le_rfl (hi.trans (namedNaturalIndex_cases i))).trans ?_
  rw [inf_iSup_eq']
  exact iSup_le fun n => le_iSup_of_le n (le_inf inf_le_right
    (bSet.eq_of_is_func_of_eq (inf_le_left.trans hFun) inf_le_right (inf_le_left.trans hIU) (inf_le_left.trans (hA n))))

set_option maxHeartbeats 950000 in
theorem namedNaturalSequence_increasing {D : B} (A : ℕ → bSet B)
    (hA : ∀ i j : ℕ, i < j → D ≤ A i ⊆ᴮ A j) :
    D ≤ namedIncreasingSequenceValue (namedNaturalSequence A) := by
  let f := namedNaturalSequence A
  have hFun : D ≤ bSet.is_func f := le_top.trans (namedNaturalSequence_functional A)
  apply le_iInf
  intro i
  apply le_iInf
  intro j
  apply le_iInf
  intro U
  apply le_iInf
  intro W
  rw [← _root_.deduction]
  let Δ := D ⊓ ((((i ∈ᴮ bSet.omega) ⊓ (j ∈ᴮ bSet.omega)) ⊓ (i ∈ᴮ j)) ⊓
    ((bSet.pair i U ∈ᴮ f) ⊓ (bSet.pair j W ∈ᴮ f)))
  have hFn := (inf_le_left : Δ ≤ D).trans hFun
  have he := namedSequenceIndex_cases A hFn (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
    (inf_le_right.trans (inf_le_right.trans inf_le_left)) (fun n => le_top.trans (namedNaturalSequence_pair A n))
  have hf := namedSequenceIndex_cases A hFn (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
    (inf_le_right.trans (inf_le_right.trans inf_le_right)) (fun n => le_top.trans (namedNaturalSequence_pair A n))
  change Δ ≤ U ⊆ᴮ W
  refine (le_inf (le_inf le_rfl he) hf).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro n
  rw [inf_iSup_eq',iSup_inf_eq']
  apply iSup_le
  intro m
  let L := (Δ ⊓ ((i =ᴮ bSet.of_nat m) ⊓ (U =ᴮ A m))) ⊓ ((j =ᴮ bSet.of_nat n) ⊓ (W =ᴮ A n))
  have hL : L ≤ D := inf_le_left.trans (inf_le_left.trans inf_le_left)
  by_cases h : m < n
  · have hEU : L ≤ U =ᴮ A m := inf_le_left.trans (inf_le_right.trans inf_le_right)
    have hEW : L ≤ W =ᴮ A n := inf_le_right.trans inf_le_right
    have hs : L ≤ A m ⊆ᴮ A n := hL.trans (hA m n h)
    have h' : L ≤ U ⊆ᴮ A n := bSet.bv_rw'' (bSet.bv_symm hEU) hs bSet.B_ext_subset_left
    exact bSet.bv_rw'' (bSet.bv_symm hEW) h' bSet.B_ext_subset_right
  · exact (bSet.check_not_mem (fun h' => h (PSet.lt_of_ofNat_mem h'))
      (bSet.mem_congr (inf_le_left.trans (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_left)
        (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))))).trans bot_le

private theorem seqUnionValue_of_namedNaturalSequence {D : B} {σ : bSet B} (A : ℕ → bSet B)
    (hA : ∀ n, D ≤ A n ∈ᴮ σ) :
    D ≤ seqUnionValue σ (namedNaturalSequence A) (namedIndexedUnion A) := by
  let f := namedNaturalSequence A
  let U := namedIndexedUnion A
  have hF := namedNaturalSequence_typed A hA
  have hEntry (n : ℕ) := namedNaturalSequence_pair A n
  apply le_iInf
  intro z
  apply le_inf
  · rw [← _root_.deduction,namedIndexedUnion_mem,inf_iSup_eq']
    apply iSup_le
    intro k
    exact le_iSup_of_le (A k) (le_inf (le_inf (inf_le_left.trans (hA k)) inf_le_right)
      (le_iSup_of_le (bSet.of_nat k) (le_inf bSet.of_nat_mem_omega (le_top.trans (hEntry k)))))
  · rw [← _root_.deduction,namedIndexedUnion_mem]
    unfold seqUnionMemberValue
    rw [inf_iSup_eq']
    apply iSup_le
    intro X
    let Δ := D ⊓ (((X ∈ᴮ σ) ⊓ (z ∈ᴮ X)) ⊓ ⨆ i : bSet B, (i ∈ᴮ bSet.omega) ⊓ (bSet.pair i X ∈ᴮ f))
    have hInd : Δ ≤ ⨆ k : ℕ, bSet.pair (bSet.of_nat k) X ∈ᴮ f := by
      rw [← omega_indexed_exists (fun i => bSet.pair i X ∈ᴮ f) bSet.B_ext_pair_mem_left]
      exact inf_le_right.trans inf_le_right
    refine (le_inf le_rfl hInd).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro k
    apply le_iSup_of_le k
    have hEq := bSet.eq_of_is_func_of_eq (inf_le_left.trans (inf_le_left.trans (hF.trans inf_le_left)))
      bSet.bv_refl (show Δ ⊓ (bSet.pair (bSet.of_nat k) X ∈ᴮ f) ≤ _ from inf_le_right)
      (le_top.trans (hEntry k))
    exact bSet.mem_congr bSet.bv_refl hEq (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))

set_option maxHeartbeats 900000 in
theorem namedSequenceMassMember_eq_known {D : B} {σ graph f : bSet B} (A P : ℕ → bSet B)
    (hf : D ≤ bSet.is_func f) (hg : D ≤ bSet.is_func graph)
    (hA : ∀ n, D ≤ A n ∈ᴮ σ) (hF : ∀ n, D ≤ bSet.pair (bSet.of_nat n) (A n) ∈ᴮ f)
    (hP : ∀ n, D ≤ bSet.pair (A n) (P n) ∈ᴮ graph) (z : bSet B) :
    D ⊓ namedSequenceMassMemberValue σ graph f z = D ⊓ (⨆ n : ℕ, z ∈ᴮ P n) := by
  let M (i : bSet B) := ⨆ U : bSet B, ⨆ p : bSet B,
    (((U ∈ᴮ σ) ⊓ (bSet.pair i U ∈ᴮ f)) ⊓ (bSet.pair U p ∈ᴮ graph)) ⊓ (z ∈ᴮ p)
  have hM : bSet.B_ext M := bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf (bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_left)
      bSet.B_ext_const) bSet.B_ext_const))
  change D ⊓ (⨆ i : bSet B, (i ∈ᴮ bSet.omega) ⊓ M i) = _
  rw [omega_indexed_exists M hM,inf_iSup_eq',inf_iSup_eq']
  apply iSup_congr
  intro n
  unfold M
  rw [inf_iSup_eq']
  apply le_antisymm
  · apply iSup_le
    intro U
    rw [inf_iSup_eq']
    apply iSup_le
    intro p
    let Δ := D ⊓ ((((U ∈ᴮ σ) ⊓ (bSet.pair (bSet.of_nat n) U ∈ᴮ f)) ⊓
      (bSet.pair U p ∈ᴮ graph)) ⊓ (z ∈ᴮ p))
    have hEq : Δ ≤ U =ᴮ A n := bSet.eq_of_is_func_of_eq (inf_le_left.trans hf) bSet.bv_refl
      (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))) (inf_le_left.trans (hF n))
    have hCut : Δ ≤ p =ᴮ P n := bSet.eq_of_is_func_of_eq (inf_le_left.trans hg) hEq
      (inf_le_right.trans (inf_le_left.trans inf_le_right)) (inf_le_left.trans (hP n))
    exact le_inf inf_le_left (bSet.mem_congr bSet.bv_refl hCut (inf_le_right.trans inf_le_right))
  · apply le_iSup_of_le (A n)
    rw [inf_iSup_eq']
    exact le_iSup_of_le (P n) (le_inf inf_le_left (le_inf (le_inf
      (le_inf (inf_le_left.trans (hA n)) (inf_le_left.trans (hF n))) (inf_le_left.trans (hP n))) inf_le_right))

private theorem namedPrefix_union_eq (E : ℕ → bSet B) :
    (⊤ : B) ≤ namedIndexedUnion (namedChargePrefix E) =ᴮ namedIndexedUnion E := by
  apply namedEvent_eq_of_mem
  intro z
  simp only [namedIndexedUnion_mem,namedChargePrefix_mem,top_inf_eq]
  exact le_antisymm (iSup_le fun _ => iSup_le fun i => le_iSup (fun n => z ∈ᴮ E n) i.val)
    (iSup_le fun n => le_iSup_of_le (n+1) (le_iSup_of_le (Fin.last n) le_rfl))

set_option maxHeartbeats 1600000 in
/-- The first-order continuity condition gives the existing countable
additivity field, by applying it to the actual finite-prefix sequence. -/
theorem namedProbabilityCountableAdd_of_continuity {G : B} {σ graph : bSet B}
    (hF : G ≤ bSet.is_function σ (roundedCutCarrier B) graph)
    (hC : G ≤ namedProbabilityContinuityValue σ graph)
    (D : B) (E : ℕ → bSet B) (r : bSet B) (p : ℕ → bSet B) (hDG : D ≤ G)
    (hP : ∀ n, D ≤ bSet.pair (namedChargePrefix E n) (p n) ∈ᴮ graph)
    (hR : D ≤ bSet.pair (namedIndexedUnion E) r ∈ᴮ graph) :
    D ≤ r =ᴮ countableCutSup p := by
  let A := namedChargePrefix E
  let U := namedIndexedUnion E
  let f := namedNaturalSequence A
  have hF' : D ≤ bSet.is_function σ (roundedCutCarrier B) graph := hDG.trans hF
  have hGraphs : D ≤ bSet.is_func graph := hF'.trans (inf_le_left.trans inf_le_left)
  have hSub : D ≤ graph ⊆ᴮ bSet.prod σ (roundedCutCarrier B) := hF'.trans inf_le_right
  have hA (n : ℕ) : D ≤ A n ∈ᴮ σ :=
    bSet.mem_left_of_prod_mem (bSet.mem_of_mem_subset hSub (hP n))
  have hRT : D ≤ r ∈ᴮ roundedCutCarrier B :=
    bSet.mem_right_of_prod_mem (bSet.mem_of_mem_subset hSub hR)
  have hf : D ≤ bSet.is_func' bSet.omega σ f := namedNaturalSequence_typed A hA
  have hMon : D ≤ namedIncreasingSequenceValue f := namedNaturalSequence_increasing A (fun i j hij => by
    apply namedEvent_subset_of_mem
    intro z
    change D ⊓ (z ∈ᴮ namedChargePrefix E i) ≤ z ∈ᴮ namedChargePrefix E j
    simp only [namedChargePrefix_mem,inf_iSup_eq']
    exact iSup_le fun k => le_iSup_of_le (⟨k.val,lt_trans k.isLt hij⟩ : Fin j) inf_le_right)
  have hU : D ≤ seqUnionValue σ f U := by
    have h0 := seqUnionValue_of_namedNaturalSequence A hA
    have he : D ≤ namedIndexedUnion A =ᴮ U := le_top.trans (namedPrefix_union_eq E)
    apply le_iInf
    intro z
    have h := h0.trans (iInf_le _ z)
    apply le_inf
    · rw [← _root_.deduction]
      have hz := bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans he))
        (inf_le_right : D ⊓ (z ∈ᴮ U) ≤ z ∈ᴮ U)
      exact (le_inf (inf_le_left.trans (h.trans biimp_mp)) hz).trans bv_imp_elim
    · rw [← _root_.deduction]
      have hz := (le_inf (inf_le_left.trans (h.trans biimp_mpr))
        (inf_le_right : D ⊓ seqUnionMemberValue f σ z ≤ seqUnionMemberValue f σ z)).trans bv_imp_elim
      exact bSet.mem_congr bSet.bv_refl (inf_le_left.trans he) hz
  have hh := (le_inf (hDG.trans (hC.trans (iInf_le _ f) |>.trans (iInf_le _ U) |>.trans (iInf_le _ r)))
    (le_inf (le_inf hf hU) (le_inf hMon hR))).trans bv_imp_elim
  apply namedCut_eq_of_checked_mem (roundedCut_subset hRT) (le_top.trans (cutName_subset _))
  intro q
  change D ⊓ (rationalTag q ∈ᴮ r) = D ⊓ (rationalTag q ∈ᴮ countableCutSup p)
  rw [countableCutSup_mem,← namedSequenceMassMember_eq_known A p (hf.trans inf_le_left) hGraphs hA
    (fun i => le_top.trans (namedNaturalSequence_pair A i)) hP]
  have hz := hh.trans (iInf_le _ (rationalTag q : bSet B))
  exact le_antisymm (le_inf inf_le_left (_root_.deduction.mpr (hz.trans biimp_mp)))
    (le_inf inf_le_left (_root_.deduction.mpr (hz.trans biimp_mpr)))

#print axioms namedProbabilityContinuityFormula_realize
#print axioms namedProbabilityCountableAdd_of_continuity
end A4CH
