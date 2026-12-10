import A4CheckedRationals
import A4FormulaSubstitution
import LeanPapers.DirectSums.Risk.IteratedSectionFiniteSums

/-! First-order syntax for the rational-risk comparison, with interpreted cut relations. -/

open Fol Lattice MeasureTheory Filter LeanPapers.DirectSums.Risk
open LeanPapers.DirectSums.Risk.FinitePrior
open scoped Flypitch bSet Classical

noncomputable section

namespace A4LearningCuts

private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := bSet (Algebra I)
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

structure ModelCutRelations (B : Type) [NontrivialCompleteBooleanAlgebra B] where
  margin : bSet B
  lower : bSet B
  upper : bSet B
  order : bSet B
  rationals : bSet B
  positiveRationals : bSet B

abbrev CutRelations (I : Type) := ModelCutRelations (Algebra I)

private def cutTests {B : Type} [NontrivialCompleteBooleanAlgebra B]
    (d : ModelCutRelations B) (e n u l : bSet B) : B :=
  (bSet.pair n u ∈ᴮ d.upper) ⊓ (bSet.pair n l ∈ᴮ d.lower) ⊓
    (bSet.pair n (bSet.pair e (bSet.pair u l)) ∈ᴮ d.margin)

private def cutAt {B : Type} [NontrivialCompleteBooleanAlgebra B] (d : ModelCutRelations B) (e n : bSet B) : B :=
  ⨆ u : bSet B, (u ∈ᴮ d.rationals) ⊓ ⨆ l : bSet B, (l ∈ᴮ d.rationals) ⊓ cutTests d e n u l

private def cutTail {B : Type} [NontrivialCompleteBooleanAlgebra B] (d : ModelCutRelations B) (e m : bSet B) : B :=
  ⨅ n : bSet B, (n ∈ᴮ bSet.omega) ⟹ ((bSet.pair m n ∈ᴮ d.order) ⟹ cutAt d e n)

/-- The Boolean-value form of the comparison. Its only parameters are
carriers, the order and margin tables, and the two risk-cut relations. -/
def learningCutValue {B : Type} [NontrivialCompleteBooleanAlgebra B] (d : ModelCutRelations B) : B :=
  ⨅ e : bSet B, (e ∈ᴮ d.positiveRationals) ⟹ ⨆ m : bSet B, (m ∈ᴮ bSet.omega) ⊓ cutTail d e m

private def cutTestsFormula : bounded_formula L_ZFC 11 :=
  bd_and (bd_and (mem' (pair' (v 2) (v 1)) (v 7)) (mem' (pair' (v 2) (v 0)) (v 6)))
    (mem' (pair' (v 2) (pair' (v 4) (pair' (v 1) (v 0)))) (v 5))

private def cutAtFormula : bounded_formula L_ZFC 9 :=
  bd_ex (bd_and (mem' (v 0) (v 8)) (bd_ex (bd_and (mem' (v 0) (v 9)) cutTestsFormula)))

private def cutTailFormula : bounded_formula L_ZFC 8 :=
  bd_all (bd_imp (mem' (v 0) ω') (bd_imp (mem' (pair' (v 1) (v 0)) (v 6)) cutAtFormula))

/-- In order, the free variables are the margin, lower and upper cuts, the
natural order, the rational carrier and the positive rational carrier. -/
def learningCutFormula : bounded_formula L_ZFC 6 :=
  bd_all (bd_imp (mem' (v 0) (v 6)) (bd_ex (bd_and (mem' (v 0) ω') cutTailFormula)))

/-- The interpretation of the first-order formula is exactly the quantified
comparison on its cut relations, including eventuality and the strict margin. -/
theorem learningCutFormula_realize {B : Type} [NontrivialCompleteBooleanAlgebra B] (d : ModelCutRelations B) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons d.margin (DVec.cons d.lower (DVec.cons d.upper (DVec.cons d.order
        (DVec.cons d.rationals (DVec.cons d.positiveRationals DVec.nil)))))) learningCutFormula DVec.nil =
      learningCutValue d := by
  simp only [learningCutFormula,cutTailFormula,cutAtFormula,cutTestsFormula,boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term_omega',boolean_realize_bounded_term,
    DVec.nth,V_forall,V_exists]
  rfl

private def truth {B : Type} [NontrivialCompleteBooleanAlgebra B] (p : Prop) : B := if p then ⊤ else ⊥

private theorem truth_inf {B : Type} [NontrivialCompleteBooleanAlgebra B] (p q : Prop) : (truth p : B) ⊓ truth q = truth (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [truth,hp,hq]

private theorem truth_imp {B : Type} [NontrivialCompleteBooleanAlgebra B] (p q : Prop) : ((truth p : B) ⟹ truth q) = truth (p → q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [truth,hp,hq,imp]

private theorem truth_iSup {B : Type} [NontrivialCompleteBooleanAlgebra B] {α : Type} (P : α → Prop) :
    (⨆ a, (truth (P a) : B)) = truth (∃ a, P a) := by
  by_cases h : ∃ a, P a
  · obtain ⟨a,ha⟩ := h
    rw [truth,if_pos ⟨a,ha⟩]
    have he : (truth (P a) : B) = ⊤ := by simp [truth,ha]
    exact le_antisymm le_top (he.ge.trans (le_iSup (fun x => truth (P x)) a))
  · rw [truth,if_neg h]
    exact le_antisymm (iSup_le fun a => by simp [truth,show ¬ P a from fun ha => h ⟨a,ha⟩]) bot_le

private theorem truth_iInf {B : Type} [NontrivialCompleteBooleanAlgebra B] {α : Type} (P : α → Prop) :
    (⨅ a, (truth (P a) : B)) = truth (∀ a, P a) := by
  by_cases h : ∀ a, P a
  · simp only [truth,if_pos (h _),if_pos h,iInf_top]
  · obtain ⟨a,ha⟩ := not_forall.mp h
    rw [truth,if_neg h]
    exact le_antisymm ((iInf_le _ a).trans_eq (show (truth (P a) : B) = ⊥ by simp [truth,ha])) bot_le

private def natTag {B : Type} [NontrivialCompleteBooleanAlgebra B] (n : ℕ) : (bSet B) := bSet.of_nat n

private theorem natTag_neq {B : Type} [NontrivialCompleteBooleanAlgebra B] {a b : ℕ} (h : a ≠ b) :
    ((natTag a : (bSet B)) =ᴮ natTag b) = ⊥ := bSet.check_bv_eq_bot_of_not_equiv (PSet.ofNat_inj h)

private def table {B : Type} [NontrivialCompleteBooleanAlgebra B] {α : Type} (tag : α → (bSet B)) (P : α → Prop) : (bSet B) :=
  bSet.check'' (fun a : {a : α // P a} => tag a.val)

private theorem mem_table {B : Type} [NontrivialCompleteBooleanAlgebra B] {α : Type} (tag : α → (bSet B))
    (hTag : ∀ {a b}, a ≠ b → (tag a =ᴮ tag b) = ⊥) (P : α → Prop) (a : α) :
    (tag a ∈ᴮ table tag P) = truth (P a) := by
  rw [bSet.mem_unfold]
  change (⨆ b : {b : α // P b}, (⊤ : B) ⊓ (tag a =ᴮ tag b.val)) = _
  simp only [top_inf_eq]
  by_cases h : P a
  · rw [truth,if_pos h]
    exact le_antisymm le_top (le_iSup_of_le ⟨a,h⟩ bSet.bv_refl)
  · rw [truth,if_neg h]
    apply le_antisymm (iSup_le fun b => ?_) bot_le
    have he : a ≠ b.val := fun hab => h (hab.symm ▸ b.property)
    exact (hTag he).le

private theorem pairTag_neq {B : Type} [NontrivialCompleteBooleanAlgebra B] {α β : Type} {s : α → (bSet B)} {t : β → (bSet B)}
    (ha : ∀ {a b}, a ≠ b → (s a =ᴮ s b) = ⊥) (hb : ∀ {a b}, a ≠ b → (t a =ᴮ t b) = ⊥)
    {a b : α × β} (h : a ≠ b) :
    (bSet.pair (s a.1) (t a.2) =ᴮ bSet.pair (s b.1) (t b.2)) = ⊥ := by
  apply le_antisymm _ bot_le
  have he := bSet.pair_eq_pair_iff.mp (le_rfl : (bSet.pair (s a.1) (t a.2) =ᴮ bSet.pair (s b.1) (t b.2)) ≤ _)
  by_cases h' : a.1 = b.1
  · exact he.2.trans_eq (hb (fun h'' => h (Prod.ext h' h'')))
  · exact he.1.trans_eq (ha h')

private def pairTag {B : Type} [NontrivialCompleteBooleanAlgebra B] {α β : Type} (s : α → (bSet B)) (t : β → (bSet B)) (p : α × β) : (bSet B) :=
  bSet.pair (s p.1) (t p.2)

private def checkedCutRelations (B : Type) [NontrivialCompleteBooleanAlgebra B] (upper lower : ℕ → ℚ → Prop) (r : ℕ → ℕ) : ModelCutRelations B where
  upper := table (pairTag natTag modelRationalNameTag) (fun p : ℕ × ℚ => upper p.1 p.2)
  lower := table (pairTag natTag modelRationalNameTag) (fun p : ℕ × ℚ => lower p.1 p.2)
  margin := table (pairTag natTag (pairTag modelRationalNameTag (pairTag modelRationalNameTag modelRationalNameTag)))
    (fun p : ℕ × ℚ × ℚ × ℚ => p.2.2.1 < p.2.1 * min 1 ((r p.1:ℚ)*p.2.2.2))
  order := table (pairTag natTag natTag) (fun p : ℕ × ℕ => p.1 ≤ p.2)
  rationals := modelRationalNameCarrier B
  positiveRationals := bSet.check'' (fun q : {q : ℚ // 0 < q} => modelRationalNameTag q.val)

private theorem cutTests_ext_l {B : Type} [NontrivialCompleteBooleanAlgebra B] (d : ModelCutRelations B) (e n u : (bSet B)) : bSet.B_ext (cutTests d e n u) :=
  bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)
    (bSet.B_ext_pair_right (bSet.B_ext_pair_right bSet.B_ext_pair_mem_right))

private theorem cutTests_ext_u {B : Type} [NontrivialCompleteBooleanAlgebra B] (d : ModelCutRelations B) (e n l : (bSet B)) :
    bSet.B_ext (fun u => cutTests d e n u l) :=
  bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_pair_mem_right bSet.B_ext_const)
    (bSet.B_ext_pair_left (bSet.B_ext_pair_right bSet.B_ext_pair_mem_right))

private theorem cutAt_ext_n {B : Type} [NontrivialCompleteBooleanAlgebra B] (d : ModelCutRelations B) (e : (bSet B)) : bSet.B_ext (cutAt d e) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_pair_mem_left bSet.B_ext_pair_mem_left)
      bSet.B_ext_pair_mem_left))))

private theorem cutAt_ext_e {B : Type} [NontrivialCompleteBooleanAlgebra B] (d : ModelCutRelations B) (n : (bSet B)) : bSet.B_ext (fun e => cutAt d e n) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_pair_left bSet.B_ext_pair_mem_right)))))

private theorem cutTail_ext_m {B : Type} [NontrivialCompleteBooleanAlgebra B] (d : ModelCutRelations B) (e : (bSet B)) : bSet.B_ext (cutTail d e) :=
  bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
    (h₂ := bSet.B_ext_imp (h₁ := bSet.B_ext_pair_mem_left) (h₂ := bSet.B_ext_const)))

private theorem cutTail_ext_e {B : Type} [NontrivialCompleteBooleanAlgebra B] (d : ModelCutRelations B) :
    bSet.B_ext (fun e => ⨆ m : (bSet B), (m ∈ᴮ bSet.omega) ⊓ cutTail d e m) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iInf (h := fun n =>
    bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := cutAt_ext_e d n)))))

private theorem nat_all {B : Type} [NontrivialCompleteBooleanAlgebra B] (P : (bSet B) → B) (hP : bSet.B_ext P) :
    (⨅ n : (bSet B), (n ∈ᴮ bSet.omega) ⟹ P n) = ⨅ n : ℕ, P (natTag n) := by
  refine (bSet.bounded_forall (v := (bSet.omega : (bSet B))) (ϕ := P) (h_congr := hP)).symm.trans ?_
  simp only [bSet.omega_bval,bSet.omega_func,top_imp]
  exact le_antisymm (le_iInf fun n => iInf_le _ (ULift.up n)) (le_iInf fun n => iInf_le _ n.down)

private theorem nat_exists {B : Type} [NontrivialCompleteBooleanAlgebra B] (P : (bSet B) → B) (hP : bSet.B_ext P) :
    (⨆ n : (bSet B), (n ∈ᴮ bSet.omega) ⊓ P n) = ⨆ n : ℕ, P (natTag n) := by
  refine (bSet.bounded_exists (v := (bSet.omega : (bSet B))) (ϕ := P) (h_congr := hP)).symm.trans ?_
  simp only [bSet.omega_bval,bSet.omega_func,top_inf_eq]
  exact le_antisymm (iSup_le fun n => le_iSup (fun k : ℕ => P (natTag k)) n.down)
    (iSup_le fun n => le_iSup (fun k : (bSet.omega : (bSet B)).type => P (bSet.of_nat k.down)) (ULift.up n))

private theorem checkedCutTests {B : Type} [NontrivialCompleteBooleanAlgebra B] (upper lower : ℕ → ℚ → Prop) (r : ℕ → ℕ) (e u l : ℚ) (n : ℕ) :
    cutTests (checkedCutRelations B upper lower r) (modelRationalNameTag e) (natTag n) (modelRationalNameTag u) (modelRationalNameTag l) =
      truth (upper n u ∧ lower n l ∧ u < e * min 1 ((r n:ℚ)*l)) := by
  let qtag : ℚ → (bSet B) := modelRationalNameTag
  let ntag : ℕ → (bSet B) := natTag
  have hTagQ : ∀ {a b}, a ≠ b → (qtag a =ᴮ qtag b) = ⊥ := modelRationalNameTag_neq
  have hTagN : ∀ {a b}, a ≠ b → (ntag a =ᴮ ntag b) = ⊥ := natTag_neq
  have hPair := mem_table (pairTag ntag qtag) (pairTag_neq hTagN hTagQ)
  have hUpper := hPair (fun p => upper p.1 p.2) (n,u)
  have hLower := hPair (fun p => lower p.1 p.2) (n,l)
  have hMargin := mem_table (pairTag ntag (pairTag qtag (pairTag qtag qtag)))
    (pairTag_neq hTagN (pairTag_neq hTagQ (pairTag_neq hTagQ hTagQ)))
    (fun p => p.2.2.1 < p.2.1 * min 1 ((r p.1:ℚ)*p.2.2.2)) (n,e,u,l)
  change (pairTag ntag qtag (n,u) ∈ᴮ table (pairTag ntag qtag) (fun p => upper p.1 p.2)) ⊓
    (pairTag ntag qtag (n,l) ∈ᴮ table (pairTag ntag qtag) (fun p => lower p.1 p.2)) ⊓
    (pairTag ntag (pairTag qtag (pairTag qtag qtag)) (n,e,u,l) ∈ᴮ
      table (pairTag ntag (pairTag qtag (pairTag qtag qtag)))
        (fun p => p.2.2.1 < p.2.1 * min 1 ((r p.1:ℚ)*p.2.2.2))) = _
  rw [hUpper,hLower,hMargin,truth_inf,truth_inf,and_assoc]

private theorem checkedCutAt {B : Type} [NontrivialCompleteBooleanAlgebra B] (upper lower : ℕ → ℚ → Prop) (r : ℕ → ℕ) (e : ℚ) (n : ℕ) :
    cutAt (checkedCutRelations B upper lower r) (modelRationalNameTag e) (natTag n) =
      truth (∃ u l : ℚ, upper n u ∧ lower n l ∧ u < e * min 1 ((r n:ℚ)*l)) := by
  let d := checkedCutRelations B upper lower r
  have hu : bSet.B_ext (fun u => ⨆ l : (bSet B), (l ∈ᴮ d.rationals) ⊓ cutTests d (modelRationalNameTag e) (natTag n) u l) :=
    bSet.B_ext_iSup (h := fun l => bSet.B_ext_inf bSet.B_ext_const (cutTests_ext_u d _ _ l))
  unfold cutAt
  refine (modelRationalNameCarrier_exists _ hu).trans ?_
  calc
    _ = ⨆ u : ℚ, truth (∃ l : ℚ, upper n u ∧ lower n l ∧ u < e * min 1 ((r n:ℚ)*l)) := by
      apply iSup_congr
      intro u
      exact (modelRationalNameCarrier_exists _ (cutTests_ext_l d _ _ _)).trans
        ((iSup_congr fun l => checkedCutTests upper lower r e u l n).trans (truth_iSup _))
    _ = _ := truth_iSup _

private theorem checkedCutTail {B : Type} [NontrivialCompleteBooleanAlgebra B] (upper lower : ℕ → ℚ → Prop) (r : ℕ → ℕ) (e : ℚ) (m : ℕ) :
    cutTail (checkedCutRelations B upper lower r) (modelRationalNameTag e) (natTag m) =
      truth (∀ n ≥ m, ∃ u l : ℚ, upper n u ∧ lower n l ∧ u < e * min 1 ((r n:ℚ)*l)) := by
  let d := checkedCutRelations B upper lower r
  have hExt : bSet.B_ext (fun n => (bSet.pair (natTag m) n ∈ᴮ d.order) ⟹ cutAt d (modelRationalNameTag e) n) :=
    bSet.B_ext_imp (h₁ := bSet.B_ext_pair_mem_right) (h₂ := cutAt_ext_n d _)
  unfold cutTail
  refine (nat_all _ hExt).trans ((iInf_congr fun n => ?_).trans (truth_iInf _))
  let T := table (pairTag (natTag (B := B)) natTag) (fun p : ℕ × ℕ => p.1 ≤ p.2)
  change ((pairTag natTag natTag (m,n) ∈ᴮ T) ⟹ cutAt d (modelRationalNameTag e) (natTag n)) = _
  have ho : (pairTag natTag natTag (m,n) ∈ᴮ T) = truth (m ≤ n) :=
    mem_table (pairTag natTag natTag) (pairTag_neq natTag_neq natTag_neq) _ _
  change (_ ⟹ cutAt (checkedCutRelations B upper lower r) (modelRationalNameTag e) (natTag n)) = _
  rw [ho,checkedCutAt upper lower r e n,truth_imp]

private theorem checkedLearningCutValue {B : Type} [NontrivialCompleteBooleanAlgebra B] (upper lower : ℕ → ℚ → Prop) (r : ℕ → ℕ) :
    (learningCutValue (checkedCutRelations B upper lower r) : B) =
      truth (∀ e : ℚ, 0 < e → ∀ᶠ n : ℕ in atTop, ∃ u l : ℚ,
        upper n u ∧ lower n l ∧ u < e * min 1 ((r n:ℚ)*l)) := by
  let d := checkedCutRelations B upper lower r
  unfold learningCutValue
  refine (bSet.bounded_forall (v := d.positiveRationals) (h_congr := cutTail_ext_e d)).symm.trans ?_
  change (⨅ e : {e : ℚ // 0 < e}, (⊤ : B) ⟹ (⨆ m : (bSet B), (m ∈ᴮ bSet.omega) ⊓
    cutTail d (modelRationalNameTag e.val) m)) = _
  simp only [top_imp]
  calc
    _ = ⨅ e : {e : ℚ // 0 < e}, truth (∃ m : ℕ, ∀ n ≥ m, ∃ u l : ℚ,
        upper n u ∧ lower n l ∧ u < e.val * min 1 ((r n:ℚ)*l)) := by
      apply iInf_congr
      intro e
      exact (nat_exists _ (cutTail_ext_m d _)).trans
        ((iSup_congr fun m => checkedCutTail upper lower r e.val m).trans (truth_iSup _))
    _ = _ := by rw [truth_iInf]; congr 1; simp only [Subtype.forall,Filter.eventually_atTop]

private def weightedCutTable {B : Type} [NontrivialCompleteBooleanAlgebra B] (w : ℕ → ℚ → B) : (bSet B) :=
  bSet.mk (ℕ × ℚ) (pairTag natTag modelRationalNameTag) (fun p => w p.1 p.2)

theorem booleanWeightedCutTable_mem {B : Type} [NontrivialCompleteBooleanAlgebra B] (w : ℕ → ℚ → B) (n : ℕ) (q : ℚ) :
    (bSet.pair (natTag n) (modelRationalNameTag q) ∈ᴮ weightedCutTable w) = w n q := by
  rw [bSet.mem_unfold]
  change (⨆ p : ℕ × ℚ, w p.1 p.2 ⊓
    (pairTag natTag modelRationalNameTag (n,q) =ᴮ pairTag natTag modelRationalNameTag p)) = _
  apply le_antisymm
  · apply iSup_le
    intro p
    by_cases h : (n,q) = p
    · subst p
      exact inf_le_left
    · have hne := pairTag_neq (B := B) natTag_neq modelRationalNameTag_neq h
      change (pairTag (natTag (B := B)) modelRationalNameTag (n,q) =ᴮ pairTag natTag modelRationalNameTag p) = ⊥ at hne
      rw [hne,inf_bot_eq]
      exact bot_le
  · exact le_iSup_of_le (n,q) (le_inf le_rfl bSet.bv_refl)

/-- Keep the exact rational arithmetic and window order; populate the two
cut tables with the Boolean values of their internal rule formulas. -/
def booleanModelCutRelations {B : Type} [NontrivialCompleteBooleanAlgebra B] (upper lower : ℕ → ℚ → B)
    (r : ℕ → ℕ) : ModelCutRelations B :=
  { checkedCutRelations B (fun _ _ => True) (fun _ _ => True) r with
    upper := weightedCutTable upper
    lower := weightedCutTable lower }

private theorem modelCutAt {B : Type} [NontrivialCompleteBooleanAlgebra B] (upper lower : ℕ → ℚ → B) (r : ℕ → ℕ) (e : ℚ) (n : ℕ) :
    cutAt (booleanModelCutRelations upper lower r) (modelRationalNameTag e) (natTag n) =
      ⨆ (u : ℚ) (l : ℚ), upper n u ⊓ lower n l ⊓ truth (u < e * min 1 ((r n:ℚ)*l)) := by
  let d := booleanModelCutRelations upper lower r
  have hu : bSet.B_ext (fun u => ⨆ l : (bSet B), (l ∈ᴮ d.rationals) ⊓ cutTests d (modelRationalNameTag e) (natTag n) u l) :=
    bSet.B_ext_iSup (h := fun l => bSet.B_ext_inf bSet.B_ext_const (cutTests_ext_u d _ _ l))
  unfold cutAt
  refine (modelRationalNameCarrier_exists _ hu).trans (iSup_congr fun u => ?_)
  refine (modelRationalNameCarrier_exists _ (cutTests_ext_l d _ _ _)).trans (iSup_congr fun l => ?_)
  have hMargin := mem_table (pairTag (natTag (B := B)) (pairTag modelRationalNameTag (pairTag modelRationalNameTag modelRationalNameTag)))
    (pairTag_neq natTag_neq (pairTag_neq modelRationalNameTag_neq (pairTag_neq modelRationalNameTag_neq modelRationalNameTag_neq)))
    (fun p => p.2.2.1 < p.2.1 * min 1 ((r p.1:ℚ)*p.2.2.2)) (n,e,u,l)
  change ((bSet.pair (natTag n) (modelRationalNameTag u) ∈ᴮ weightedCutTable upper) ⊓
    (bSet.pair (natTag n) (modelRationalNameTag l) ∈ᴮ weightedCutTable lower) ⊓ _) = _
  rw [booleanWeightedCutTable_mem,booleanWeightedCutTable_mem]
  exact congrArg (fun b => upper n u ⊓ lower n l ⊓ b) hMargin

private theorem modelCutTail {B : Type} [NontrivialCompleteBooleanAlgebra B] (upper lower : ℕ → ℚ → B) (r : ℕ → ℕ) (e : ℚ) (m : ℕ) :
    cutTail (booleanModelCutRelations upper lower r) (modelRationalNameTag e) (natTag m) =
      ⨅ n : ℕ, truth (m ≤ n) ⟹ ⨆ (u : ℚ) (l : ℚ), upper n u ⊓ lower n l ⊓ truth (u < e * min 1 ((r n:ℚ)*l)) := by
  let d := booleanModelCutRelations upper lower r
  have hExt : bSet.B_ext (fun n => (bSet.pair (natTag m) n ∈ᴮ d.order) ⟹ cutAt d (modelRationalNameTag e) n) :=
    bSet.B_ext_imp (h₁ := bSet.B_ext_pair_mem_right) (h₂ := cutAt_ext_n d _)
  unfold cutTail
  refine (nat_all _ hExt).trans (iInf_congr fun n => ?_)
  have ho := mem_table (pairTag (natTag (B := B)) natTag) (pairTag_neq natTag_neq natTag_neq)
    (fun p : ℕ × ℕ => p.1 ≤ p.2) (m,n)
  change ((pairTag natTag natTag (m,n) ∈ᴮ table (pairTag natTag natTag) (fun p : ℕ × ℕ => p.1 ≤ p.2)) ⟹
    cutAt (booleanModelCutRelations upper lower r) (modelRationalNameTag e) (natTag n)) = _
  rw [ho,modelCutAt upper lower r e n]

/-- The convergence formula consumes the populated internal cut relations.
The resulting Boolean values can vary with the forcing condition, rather
than being checked external truths. -/
theorem booleanModelLearningCutValue {B : Type} [NontrivialCompleteBooleanAlgebra B] (upper lower : ℕ → ℚ → B) (r : ℕ → ℕ) :
    learningCutValue (booleanModelCutRelations upper lower r) =
      ⨅ e : {e : ℚ // 0 < e}, ⨆ m : ℕ, ⨅ n : ℕ, truth (m ≤ n) ⟹
        ⨆ (u : ℚ) (l : ℚ), upper n u ⊓ lower n l ⊓ truth (u < e.val * min 1 ((r n:ℚ)*l)) := by
  let d := booleanModelCutRelations upper lower r
  unfold learningCutValue
  refine (bSet.bounded_forall (v := d.positiveRationals) (h_congr := cutTail_ext_e d)).symm.trans ?_
  change (⨅ e : {e : ℚ // 0 < e}, (⊤ : B) ⟹ (⨆ m : (bSet B), (m ∈ᴮ bSet.omega) ⊓
    cutTail d (modelRationalNameTag e.val) m)) = _
  simp only [top_imp]
  apply iInf_congr
  intro e
  exact (nat_exists _ (cutTail_ext_m d _)).trans (iSup_congr fun m => modelCutTail upper lower r e.val m)

theorem booleanModelLearningCutValue_explicit {B : Type} [NontrivialCompleteBooleanAlgebra B]
    (upper lower : ℕ → ℚ → B) (r : ℕ → ℕ) :
    learningCutValue (booleanModelCutRelations upper lower r) =
      ⨅ e : {e : ℚ // 0 < e}, ⨆ m : ℕ, ⨅ n : ℕ, ((if m ≤ n then ⊤ else ⊥) : B) ⟹
        ⨆ (u : ℚ) (l : ℚ), upper n u ⊓ lower n l ⊓ (if u < e.val * min 1 ((r n : ℚ)*l) then ⊤ else ⊥) := by
  have exactTruth (p : Prop) [Decidable p] : (truth p : B) = if p then ⊤ else ⊥ := by
    by_cases h : p <;> simp [truth,h]
  simpa only [exactTruth] using booleanModelLearningCutValue upper lower r

theorem weightedCutTable_mem {I : Type} (w : ℕ → ℚ → Algebra I) (n : ℕ) (q : ℚ) :
    (bSet.pair (natTag n) (rationalNameTag q) ∈ᴮ weightedCutTable w) = w n q :=
  booleanWeightedCutTable_mem w n q

def modelCutRelations {I : Type} (upper lower : ℕ → ℚ → Algebra I) (r : ℕ → ℕ) : CutRelations I :=
  booleanModelCutRelations upper lower r

theorem modelLearningCutValue {I : Type} (upper lower : ℕ → ℚ → Algebra I) (r : ℕ → ℕ) :
    learningCutValue (modelCutRelations upper lower r) =
      ⨅ e : {e : ℚ // 0 < e}, ⨆ m : ℕ, ⨅ n : ℕ, truth (m ≤ n) ⟹
        ⨆ (u : ℚ) (l : ℚ), upper n u ⊓ lower n l ⊓ truth (u < e.val * min 1 ((r n:ℚ)*l)) :=
  booleanModelLearningCutValue upper lower r

/-- The coefficient of the clipped marginal bound can be read from an
actual named repeat-count graph. Its value may vary on Boolean bands. -/
def namedRepeatMargin {B : Type} [NontrivialCompleteBooleanAlgebra B] (repeatGraph : bSet B)
    (n : ℕ) (e u l : ℚ) : B :=
  ⨆ r : ℕ, (bSet.pair (natTag n) (natTag r) ∈ᴮ repeatGraph) ⊓
    truth (u < e * min 1 ((r : ℚ) * l))

private def namedRepeatMarginTable {B : Type} [NontrivialCompleteBooleanAlgebra B] (repeatGraph : bSet B) : bSet B :=
  bSet.mk (ℕ × ℚ × ℚ × ℚ) (pairTag natTag (pairTag modelRationalNameTag (pairTag modelRationalNameTag modelRationalNameTag)))
    (fun p => namedRepeatMargin repeatGraph p.1 p.2.1 p.2.2.1 p.2.2.2)

private theorem namedRepeatMarginTable_mem {B : Type} [NontrivialCompleteBooleanAlgebra B]
    (repeatGraph : bSet B) (n : ℕ) (e u l : ℚ) :
    (pairTag (natTag (B := B)) (pairTag modelRationalNameTag (pairTag modelRationalNameTag modelRationalNameTag))
      (n,e,u,l) ∈ᴮ namedRepeatMarginTable repeatGraph) = namedRepeatMargin repeatGraph n e u l := by
  rw [bSet.mem_unfold]
  apply le_antisymm
  · apply iSup_le
    intro p
    by_cases hp : (n,e,u,l) = p
    · subst p
      exact inf_le_left
    · have he := pairTag_neq (B := B) natTag_neq
        (pairTag_neq modelRationalNameTag_neq (pairTag_neq modelRationalNameTag_neq modelRationalNameTag_neq)) hp
      change namedRepeatMargin repeatGraph p.1 p.2.1 p.2.2.1 p.2.2.2 ⊓
        (pairTag (natTag (B := B)) (pairTag modelRationalNameTag (pairTag modelRationalNameTag modelRationalNameTag))
          (n,e,u,l) =ᴮ pairTag natTag (pairTag modelRationalNameTag (pairTag modelRationalNameTag modelRationalNameTag)) p) ≤ _
      exact (inf_le_right.trans_eq he).trans bot_le
  · exact le_iSup_of_le (n,e,u,l) (le_inf le_rfl bSet.bv_refl)

def booleanNamedRepeatCutRelations {B : Type} [NontrivialCompleteBooleanAlgebra B] (u l : ℕ → ℚ → B)
    (repeatGraph : bSet B) : ModelCutRelations B :=
  { booleanModelCutRelations u l (fun _ => 0) with margin := namedRepeatMarginTable repeatGraph }

private theorem namedRepeatCutAt {B : Type} [NontrivialCompleteBooleanAlgebra B] (upper lower : ℕ → ℚ → B)
    (repeatGraph : bSet B) (e : ℚ) (n : ℕ) :
    cutAt (booleanNamedRepeatCutRelations upper lower repeatGraph) (modelRationalNameTag e) (natTag n) =
      ⨆ (u : ℚ) (l : ℚ), upper n u ⊓ lower n l ⊓ namedRepeatMargin repeatGraph n e u l := by
  let d := booleanNamedRepeatCutRelations upper lower repeatGraph
  have hu : bSet.B_ext (fun u => ⨆ l : bSet B, (l ∈ᴮ d.rationals) ⊓
      cutTests d (modelRationalNameTag e) (natTag n) u l) :=
    bSet.B_ext_iSup (h := fun l => bSet.B_ext_inf bSet.B_ext_const (cutTests_ext_u d _ _ l))
  unfold cutAt
  refine (modelRationalNameCarrier_exists _ hu).trans (iSup_congr fun u => ?_)
  refine (modelRationalNameCarrier_exists _ (cutTests_ext_l d _ _ _)).trans (iSup_congr fun l => ?_)
  change ((bSet.pair (natTag n) (modelRationalNameTag u) ∈ᴮ weightedCutTable upper) ⊓
    (bSet.pair (natTag n) (modelRationalNameTag l) ∈ᴮ weightedCutTable lower) ⊓
    (pairTag (natTag (B := B)) (pairTag modelRationalNameTag (pairTag modelRationalNameTag modelRationalNameTag))
      (n,e,u,l) ∈ᴮ namedRepeatMarginTable repeatGraph)) = _
  rw [booleanWeightedCutTable_mem,booleanWeightedCutTable_mem,namedRepeatMarginTable_mem]

private theorem namedRepeatCutTail {B : Type} [NontrivialCompleteBooleanAlgebra B]
    (upper lower : ℕ → ℚ → B) (repeatGraph : bSet B) (e : ℚ) (m : ℕ) :
    cutTail (booleanNamedRepeatCutRelations upper lower repeatGraph) (modelRationalNameTag e) (natTag m) =
      ⨅ n : ℕ, truth (m ≤ n) ⟹
        ⨆ (u : ℚ) (l : ℚ), upper n u ⊓ lower n l ⊓ namedRepeatMargin repeatGraph n e u l := by
  let d := booleanNamedRepeatCutRelations upper lower repeatGraph
  have hExt : bSet.B_ext (fun n => (bSet.pair (natTag m) n ∈ᴮ d.order) ⟹ cutAt d (modelRationalNameTag e) n) :=
    bSet.B_ext_imp (h₁ := bSet.B_ext_pair_mem_right) (h₂ := cutAt_ext_n d _)
  unfold cutTail
  refine (nat_all _ hExt).trans (iInf_congr fun n => ?_)
  have ho := mem_table (pairTag (natTag (B := B)) natTag) (pairTag_neq natTag_neq natTag_neq)
    (fun p : ℕ × ℕ => p.1 ≤ p.2) (m,n)
  change ((pairTag natTag natTag (m,n) ∈ᴮ table (pairTag natTag natTag) (fun p : ℕ × ℕ => p.1 ≤ p.2)) ⟹
    cutAt (booleanNamedRepeatCutRelations upper lower repeatGraph) (modelRationalNameTag e) (natTag n)) = _
  rw [ho,namedRepeatCutAt upper lower repeatGraph e n]

theorem booleanNamedRepeatLearningCutValue {B : Type} [NontrivialCompleteBooleanAlgebra B]
    (upper lower : ℕ → ℚ → B) (repeatGraph : bSet B) :
    learningCutValue (booleanNamedRepeatCutRelations upper lower repeatGraph) =
      ⨅ e : {e : ℚ // 0 < e}, ⨆ m : ℕ, ⨅ n : ℕ, truth (m ≤ n) ⟹
        ⨆ (u : ℚ) (l : ℚ), upper n u ⊓ lower n l ⊓ namedRepeatMargin repeatGraph n e.val u l := by
  let d := booleanNamedRepeatCutRelations upper lower repeatGraph
  unfold learningCutValue
  refine (bSet.bounded_forall (v := d.positiveRationals) (h_congr := cutTail_ext_e d)).symm.trans ?_
  change (⨅ e : {e : ℚ // 0 < e}, (⊤ : B) ⟹ (⨆ m : bSet B, (m ∈ᴮ bSet.omega) ⊓
    cutTail d (modelRationalNameTag e.val) m)) = _
  simp only [top_imp]
  apply iInf_congr
  intro e
  exact (nat_exists _ (cutTail_ext_m d _)).trans (iSup_congr fun m => namedRepeatCutTail upper lower repeatGraph e.val m)

/-- Local comparisons at every repeat-count lookup refute the same
literal asymptotic formula without making those counts checked names. -/
theorem booleanNamedRepeatLearningFormula_false {B : Type} [NontrivialCompleteBooleanAlgebra B]
    {G : B} (upper lower : ℕ → ℚ → B) (repeatGraph : bSet B)
    (c : ℚ) (hc : 0 < c)
    (hGap : ∀ (n r : ℕ) (u l : ℚ), u < c * min 1 ((r : ℚ)*l) →
      (G ⊓ (bSet.pair (natTag n) (natTag r) ∈ᴮ repeatGraph)) ⊓ (upper n u ⊓ lower n l) ≤ ⊥) :
    let d := booleanNamedRepeatCutRelations upper lower repeatGraph
    G ≤ (boolean_realize_bounded_formula (S := V B)
      (DVec.cons d.margin (DVec.cons d.lower (DVec.cons d.upper (DVec.cons d.order
        (DVec.cons d.rationals (DVec.cons d.positiveRationals DVec.nil)))))) learningCutFormula DVec.nil)ᶜ := by
  dsimp only
  rw [learningCutFormula_realize,booleanNamedRepeatLearningCutValue]
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  refine (inf_le_inf_left _ (iInf_le _ (⟨c,hc⟩ : {e : ℚ // 0 < e}))).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro m
  refine (inf_le_inf_left _ (iInf_le _ m)).trans ?_
  rw [show truth (m ≤ m) = (⊤ : B) from if_pos le_rfl,top_imp,inf_iSup_eq']
  apply iSup_le
  intro u
  rw [inf_iSup_eq']
  apply iSup_le
  intro l
  unfold namedRepeatMargin
  rw [inf_iSup_eq',inf_iSup_eq']
  apply iSup_le
  intro r
  by_cases h : u < c * min 1 ((r : ℚ)*l)
  · rw [truth,if_pos h,inf_top_eq]
    exact (le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_right))
      (inf_le_right.trans inf_le_left)).trans (hGap m r u l h)
  · rw [truth,if_neg h,inf_bot_eq,inf_bot_eq,inf_bot_eq]

#print axioms booleanNamedRepeatLearningFormula_false

open CountablySupported

/-- The cut relations for the actual original test-first learning law, on
checked natural sample sizes and checked rational thresholds. -/
def iidCutRelations {I X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (J : Type) (D : Measure X) (h : I → X → Y) (r : ℕ → ℕ) : CutRelations J :=
  checkedCutRelations (Algebra J)
    (fun n => IteratedRiskUpperCut (Measure.pi (fun _ : Fin (n+1) => Measure.pi (fun _ : Fin (r n) => D)))
      (Measure.pi (fun _ : Fin (r n) => D))
      (splitTraining (productConcept (r n) h)) (splitTest (productConcept (r n) h)))
    (fun n => IteratedRiskLowerCut (Measure.pi (fun _ : Fin (n+1) => D)) D (splitTraining h) (splitTest h)) r

/-- The checked cut relations realize the exact original comparison. This
theorem applies to a given Borel learning class with the original risk. -/
theorem learningCutValue_eq_iidAsymptoticSeparation {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSingletonClass Y]
    (J : Type) (D : Measure X) [IsProbabilityMeasure D]
    (H : Set {h : X → Y // Measurable h}) [Nonempty (BorelConcept H)] (r : ℕ → ℕ) :
    let h := fun f : BorelConcept H => f.val.val
    learningCutValue (iidCutRelations J D h r) = if IidAsymptoticSeparation D h r then ⊤ else ⊥ := by
  let h := fun f : BorelConcept H => f.val.val
  change learningCutValue (iidCutRelations J D h r) = truth (IidAsymptoticSeparation D h r)
  have he : IidAsymptoticSeparation D h r ↔ IidRuleCutSeparation D h r :=
    iidBorelAsymptoticSeparation_iff_ruleCuts D H r
  rw [he]
  exact checkedLearningCutValue _ _ r

/-- Exact realization of the first-order comparison on the checked risk-cut
relations of a specified Borel learning class. -/
theorem learningCutFormula_eq_iidAsymptoticSeparation {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSingletonClass Y]
    (J : Type) (D : Measure X) [IsProbabilityMeasure D]
    (H : Set {h : X → Y // Measurable h}) [Nonempty (BorelConcept H)] (r : ℕ → ℕ) :
    let h := fun f : BorelConcept H => f.val.val
    let d := iidCutRelations J D h r
    boolean_realize_bounded_formula (S := V (Algebra J))
      (DVec.cons d.margin (DVec.cons d.lower (DVec.cons d.upper (DVec.cons d.order
        (DVec.cons d.rationals (DVec.cons d.positiveRationals DVec.nil)))))) learningCutFormula DVec.nil =
      if IidAsymptoticSeparation D h r then ⊤ else ⊥ :=
  (learningCutFormula_realize _).trans (learningCutValue_eq_iidAsymptoticSeparation J D H r)

#print axioms learningCutFormula_realize
#print axioms learningCutValue_eq_iidAsymptoticSeparation
#print axioms learningCutFormula_eq_iidAsymptoticSeparation
#print axioms weightedCutTable_mem
#print axioms modelLearningCutValue
#print axioms booleanModelLearningCutValue_explicit

end A4LearningCuts
