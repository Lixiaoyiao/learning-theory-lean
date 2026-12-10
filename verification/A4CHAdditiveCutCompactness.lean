import A4CHScoreBitCompactness
import A4BooleanDedekindCuts
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Finite feasibility for bounded, finitely additive internal mass coordinates.
Closed threshold bits are compact. Taking the strict interior gives genuine
rounded rational cuts, and two finite threshold tests enforce exact addition. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

private theorem local_inf {B : Type*} [BooleanAlgebra B] {G a b c d : B}
    (ha : G ⊓ a = G ⊓ c) (hb : G ⊓ b = G ⊓ d) :
    G ⊓ (a ⊓ b) = G ⊓ (c ⊓ d) := by
  calc
    G ⊓ (a ⊓ b) = (G ⊓ a) ⊓ b := (inf_assoc _ _ _).symm
    _ = (G ⊓ c) ⊓ b := congrArg (· ⊓ b) ha
    _ = (G ⊓ b) ⊓ c := inf_right_comm _ _ _
    _ = (G ⊓ d) ⊓ c := congrArg (· ⊓ c) hb
    _ = _ := by rw [inf_assoc,inf_comm d c]

private theorem local_sup {B : Type*} [BooleanAlgebra B] {G a b c d : B}
    (ha : G ⊓ a = G ⊓ c) (hb : G ⊓ b = G ⊓ d) :
    G ⊓ (a ⊔ b) = G ⊓ (c ⊔ d) := by simp only [inf_sup_left,ha,hb]

private theorem local_not {B : Type*} [BooleanAlgebra B] {G a b : B}
    (h : G ⊓ a = G ⊓ b) : G ⊓ aᶜ = G ⊓ bᶜ := by
  have hh (d : B) : G ⊓ (G ⊓ d)ᶜ = G ⊓ dᶜ := by
    rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  rw [← hh a,← hh b,h]

/-- Each test involves at most three rational thresholds. -/
inductive BoundedCutTest (I : Type*) (leRelation : I → I → Prop)
    (addRelation : I → I → I → Prop) where
  | low (i : I) (q : ℚ) (hq : q < 0)
  | high (i : I) (q : ℚ) (hq : 1 < q)
  | mono (i : I) (p q : ℚ) (hpq : p < q)
  | compare (i j : I) (q : ℚ) (hij : leRelation i j)
  | addLow (i j k : I) (p q r : ℚ) (hijk : addRelation i j k) (h : r < p + q)
  | addHigh (i j k : I) (p q r : ℚ) (hijk : addRelation i j k) (h : p + q < r)

variable {I : Type*} {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {L : I → I → Prop} {A : I → I → I → Prop}

/-- Closed lower-bit tests for bounded mass, domination, and additive triples. -/
def BoundedCutTest.constraint (test : BoundedCutTest I L A) :
    FinitaryBooleanConstraint (I × ℚ) B :=
  match test with
  | .low i q _ =>
    ⟨{(i,q)}, fun w => w (i,q), fun _ _ _ h => h _ (by simp)⟩
  | .high i q _ =>
    ⟨{(i,q)}, fun w => (w (i,q))ᶜ, fun _ _ _ h => local_not (h _ (by simp))⟩
  | .mono i p q _ =>
    ⟨{(i,p),(i,q)}, fun w => (w (i,q))ᶜ ⊔ w (i,p),
      fun _ _ _ h => local_sup (local_not (h _ (by simp))) (h _ (by simp) )⟩
  | .compare i j q _ =>
    ⟨{(i,q),(j,q)}, fun w => (w (i,q))ᶜ ⊔ w (j,q),
      fun _ _ _ h => local_sup (local_not (h _ (by simp))) (h _ (by simp))⟩
  | .addLow i j k p q r _ _ =>
    ⟨{(i,p),(j,q),(k,r)}, fun w => (w (i,p) ⊓ w (j,q))ᶜ ⊔ w (k,r),
      fun _ _ _ h => local_sup (local_not (local_inf (h _ (by simp)) (h _ (by simp))))
        (h _ (by simp))⟩
  | .addHigh i j k p q r _ _ =>
    ⟨{(i,p),(j,q),(k,r)}, fun w => ((w (i,p))ᶜ ⊓ (w (j,q))ᶜ)ᶜ ⊔ (w (k,r))ᶜ,
      fun _ _ _ h => local_sup
        (local_not (local_inf (local_not (h _ (by simp))) (local_not (h _ (by simp)))))
        (local_not (h _ (by simp)))⟩

private def openBit (w : I × ℚ → B) (i : I) (q : ℚ) : B :=
  ⨆ r : {r : ℚ // q < r}, w (i,r.val)

private def realizedCut (w : I × ℚ → B) (i : I) : bSet B := cutName (openBit w i)

private theorem realizedCut_mem (w : I × ℚ → B) (i : I) (q : ℚ) :
    (rationalTag q ∈ᴮ realizedCut w i) = openBit w i q :=
  cutName_mem _ _

private theorem openBit_anti (w : I × ℚ → B) (i : I) {p q : ℚ} (hpq : p < q) :
    openBit w i q ≤ openBit w i p := by
  unfold openBit
  exact iSup_le fun r => le_iSup_of_le ⟨r.val,hpq.trans r.property⟩ le_rfl

private theorem openBit_open (w : I × ℚ → B) (i : I) (p : ℚ) :
    openBit w i p ≤ ⨆ q : {q : ℚ // p < q}, openBit w i q.val := by
  unfold openBit
  apply iSup_le
  intro r
  obtain ⟨q,hpq,hqr⟩ := exists_between r.property
  exact le_iSup_of_le ⟨q,hpq⟩ (le_iSup_of_le ⟨r.val,hqr⟩ le_rfl)

private theorem realizedCut_bounded {G : B} (w : I × ℚ → B)
    (hlo : ∀ i q, q < 0 → G ≤ w (i,q))
    (hhi : ∀ i q, 1 < q → G ≤ (w (i,q))ᶜ) (i : I) :
    G ≤ realizedCut w i ∈ᴮ roundedCutCarrier B ∧
      G ≤ checkedCut 0 ⊆ᴮ realizedCut w i ∧
      G ≤ realizedCut w i ⊆ᴮ checkedCut 1 := by
  have hlo' (q : ℚ) (hq : q < 0) : G ≤ openBit w i q := by
    obtain ⟨r,hqr,hr⟩ := exists_between hq
    exact (hlo i r hr).trans (le_iSup_of_le ⟨r,hqr⟩ le_rfl)
  have hhi' (q : ℚ) (hq : 1 ≤ q) : G ≤ (openBit w i q)ᶜ := by
    unfold openBit
    rw [compl_iSup]
    exact le_iInf fun r => hhi i r.val (hq.trans_lt r.property)
  refine ⟨?_,?_,?_⟩
  · rw [roundedCutCarrier_mem]
    unfold roundedCutValue
    simp only [realizedCut_mem]
    refine le_inf (le_inf (le_inf (le_inf (le_top.trans (cutName_subset _)) ?_) ?_) ?_) ?_
    · exact le_iSup_of_le (-1) (hlo' (-1) (by norm_num))
    · exact le_iSup_of_le 1 (hhi' 1 le_rfl)
    · apply le_iInf
      intro ab
      rw [← deduction]
      exact inf_le_right.trans (openBit_anti w i ab.property)
    · apply le_iInf
      intro q
      rw [← deduction]
      exact inf_le_right.trans (openBit_open w i q)
  · apply cutSubset_of_checked (C := checkedCut 0) (le_top.trans (cutName_subset _))
    intro q
    rw [checkedCut_mem,realizedCut_mem]
    by_cases hq : q < 0
    · simpa only [if_pos hq,inf_top_eq] using hlo' q hq
    · simp only [if_neg hq,inf_bot_eq,bot_le]
  · apply cutSubset_of_checked (C := realizedCut w i) (le_top.trans (cutName_subset _))
    intro q
    rw [checkedCut_mem,realizedCut_mem]
    by_cases hq : q < 1
    · exact (if_pos hq).symm ▸ le_top
    · rw [if_neg hq]
      exact (inf_le_inf_right _ (hhi' q (le_of_not_gt hq))).trans (compl_inf_eq_bot.le)

/-- Passing across a finite sequence of threshold tests, from true at its
start to false at its end, produces a consecutive true/false bracket. -/
private theorem bit_bracket (w : ℕ → B) (n : ℕ) :
    w 0 ⊓ (w n)ᶜ ≤ ⨆ j : Fin n, w j.val ⊓ (w (j.val+1))ᶜ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let s : B := ⨆ j : Fin (n+1), w j.val ⊓ (w (j.val+1))ᶜ
    have hOld : w 0 ⊓ (w n)ᶜ ≤ s := ih.trans (iSup_le fun j =>
      le_iSup_of_le (⟨j.val,j.isLt.trans (Nat.lt_succ_self _)⟩ : Fin (n+1)) le_rfl)
    have hNew : w n ⊓ (w (n+1))ᶜ ≤ s :=
      le_iSup_of_le (⟨n,Nat.lt_succ_self _⟩ : Fin (n+1)) le_rfl
    have hSplit (x y : B) : x = (x ⊓ y) ⊔ (x ⊓ yᶜ) := by
      rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
    refine (congrArg (· ≤ s) (hSplit (w 0 ⊓ (w (n+1))ᶜ) (w n))).mpr ?_
    exact sup_le ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans hNew)
      ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans hOld)

theorem finite_boolean_bracket (w : ℕ → B) (n : ℕ) :
    w 0 ⊓ (w n)ᶜ ≤ ⨆ j : Fin n, w j.val ⊓ (w (j.val+1))ᶜ :=
  bit_bracket w n

private theorem bit_bracket_rat {G : B} (w : ℚ → B) (step : ℚ) (hs : 0 < step)
    (hlo : G ≤ w (-1)) (hhi : ∀ q, 1 < q → G ≤ (w q)ᶜ) :
    G ≤ ⨆ a : ℚ, w a ⊓ (w (a+step))ᶜ := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((2 : ℚ)/step)
  let x : ℕ → ℚ := fun n => -1 + (n : ℚ)*step
  have hN' : 1 < x N := by
    change 1 < -1 + (N : ℚ)*step
    have h := (div_lt_iff₀ hs).mp hN
    linarith
  have h0 : G ≤ w (x 0) := by simpa [x] using hlo
  refine (le_inf h0 (hhi (x N) hN')).trans ((bit_bracket (w ∘ x) N).trans ?_)
  apply iSup_le
  intro j
  refine le_iSup_of_le (x j.val) ?_
  change w (x j.val) ⊓ (w (x (j.val+1)))ᶜ ≤ _
  have hx : x (j.val+1) = x j.val + step := by simp [x,Nat.cast_add]; ring
  rw [hx]

private theorem realizedCut_add {G : B} (w : I × ℚ → B)
    (hlo : ∀ i q, q < 0 → G ≤ w (i,q))
    (hhi : ∀ i q, 1 < q → G ≤ (w (i,q))ᶜ)
    (i j k : I)
    (hLower : ∀ p q r : ℚ, r < p+q → G ⊓ (w (i,p) ⊓ w (j,q)) ≤ w (k,r))
    (hUpper : ∀ p q r : ℚ, p+q < r → G ⊓ ((w (i,p))ᶜ ⊓ (w (j,q))ᶜ) ≤ (w (k,r))ᶜ) :
    G ≤ addCut (realizedCut w i) (realizedCut w j) =ᴮ realizedCut w k := by
  apply bSet.subset_ext
  · apply cutSubset_of_checked (C := addCut (realizedCut w i) (realizedCut w j))
      (le_top.trans (cutName_subset _))
    intro r
    rw [addCut_mem,realizedCut_mem,inf_iSup_eq']
    apply iSup_le
    intro pq
    simp only [realizedCut_mem]
    rcases pq with ⟨⟨p,q⟩,hpq⟩
    unfold openBit
    rw [iSup_inf_eq,inf_iSup_eq']
    apply iSup_le
    intro a
    rw [inf_iSup_eq',inf_iSup_eq']
    apply iSup_le
    intro b
    obtain ⟨s,hrs,habs⟩ := exists_between
      (show r < a.val+b.val from hpq.trans (add_lt_add a.property b.property))
    exact (hLower a.val b.val s habs).trans (le_iSup_of_le ⟨s,hrs⟩ le_rfl)
  · apply cutSubset_of_checked (C := realizedCut w k) (le_top.trans (cutName_subset _))
    intro r
    rw [realizedCut_mem,addCut_mem]
    unfold openBit
    rw [inf_iSup_eq']
    apply iSup_le
    intro s
    let step : ℚ := (s.val-r)/5
    have hStep : 0 < step := by dsimp [step]; linarith [s.property]
    let bracket (m : I) (a : ℚ) := w (m,a) ⊓ (w (m,a+step))ᶜ
    have hBracket (m : I) : G ≤ ⨆ a : ℚ, bracket m a :=
      bit_bracket_rat (fun a => w (m,a)) step hStep (hlo m (-1) (by norm_num)) (hhi m)
    have hSplit : G ⊓ w (k,s.val) ≤
        (G ⊓ w (k,s.val)) ⊓ ((⨆ a : ℚ, bracket i a) ⊓ (⨆ b : ℚ, bracket j b)) :=
      le_inf le_rfl (le_inf (inf_le_left.trans (hBracket i)) (inf_le_left.trans (hBracket j)))
    apply hSplit.trans
    rw [iSup_inf_eq,inf_iSup_eq']
    apply iSup_le
    intro a
    rw [inf_iSup_eq',inf_iSup_eq']
    apply iSup_le
    intro b
    let D := (G ⊓ w (k,s.val)) ⊓ (bracket i a ⊓ bracket j b)
    change D ≤ _
    by_cases h : a+step+(b+step) < s.val
    · have hN : D ≤ (w (k,s.val))ᶜ := (le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
          (inf_le_right.trans (inf_le_right.trans inf_le_right)))).trans (hUpper _ _ _ h)
      have hP : D ≤ w (k,s.val) := inf_le_left.trans inf_le_right
      exact ((le_inf hP hN).trans (inf_compl_eq_bot.le)).trans bot_le
    · have hSum : r < (a-step)+(b-step) := by
        have h' := le_of_not_gt h
        dsimp [step] at *
        linarith [s.property]
      exact le_iSup_of_le ⟨(a-step,b-step),hSum⟩ (le_inf
        ((inf_le_right.trans (inf_le_left.trans inf_le_left)).trans
          (by rw [realizedCut_mem]; exact le_iSup_of_le ⟨a,by linarith⟩ le_rfl))
        ((inf_le_right.trans (inf_le_right.trans inf_le_left)).trans
          (by rw [realizedCut_mem]; exact le_iSup_of_le ⟨b,by linarith⟩ le_rfl)))

/-- Simultaneous boundedness, comparison, and specified addition of named cuts. -/
def BoundedAdditiveCuts (L : I → I → Prop) (A : I → I → I → Prop)
    (G : B) (C : I → bSet B) : Prop :=
  (∀ i, G ≤ C i ∈ᴮ roundedCutCarrier B ∧
    G ≤ checkedCut 0 ⊆ᴮ C i ∧ G ≤ C i ⊆ᴮ checkedCut 1) ∧
  (∀ i j, L i j → G ≤ C i ⊆ᴮ C j) ∧
  (∀ i j k, A i j k → G ≤ addCut (C i) (C j) =ᴮ C k)

private theorem realizedCut_of_assignment (G : B) (w : (I × ℚ) → B)
    (hw : ∀ t : BoundedCutTest I L A, G ≤ t.constraint.value w) :
    BoundedAdditiveCuts L A G (realizedCut w) := by
  have hlo (i : I) (q : ℚ) (hq : q < 0) : G ≤ w (i,q) := hw (.low i q hq)
  have hhi (i : I) (q : ℚ) (hq : 1 < q) : G ≤ (w (i,q))ᶜ := hw (.high i q hq)
  refine ⟨realizedCut_bounded w hlo hhi,?_,?_⟩
  · intro i j hij
    apply cutSubset_of_checked (C := realizedCut w i) (le_top.trans (cutName_subset _))
    intro q
    simp only [realizedCut_mem,openBit]
    rw [inf_iSup_eq']
    apply iSup_le
    intro p
    apply le_iSup_of_le p
    apply le_himp_iff.mp
    simpa only [himp_eq,sup_comm] using hw (.compare i j p.val hij)
  · intro i j k hijk
    apply realizedCut_add w hlo hhi i j k
    · intro p q r h
      apply le_himp_iff.mp
      simpa only [himp_eq,sup_comm] using hw (.addLow i j k p q r hijk h)
    · intro p q r h
      apply le_himp_iff.mp
      simpa only [himp_eq,sup_comm] using hw (.addHigh i j k p q r hijk h)

/-- Finite threshold feasibility yields actual bounded named reals with all
simultaneous order inequalities and exact finite-additivity equations. -/
theorem exists_bounded_additive_named_cuts (G : B)
    (hFin : ∀ F : Finset (BoundedCutTest I L A),
      G ≤ ⨆ w : (I × ℚ) → B, ⨅ t : F, t.val.constraint.value w) :
    ∃ C : I → bSet B, BoundedAdditiveCuts L A G C := by
  obtain ⟨w,hw⟩ := exists_boolean_assignment_of_finite BoundedCutTest.constraint G hFin
  exact ⟨realizedCut w,realizedCut_of_assignment G w hw⟩

private theorem realizedCut_eq_of_bits {G : B} (w : (I × ℚ) → B) (i : I) (C : bSet B)
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B)
    (hBits : ∀ q : ℚ, G ≤ bihimp (w (i,q)) (rationalTag q ∈ᴮ C)) :
    G ≤ realizedCut w i =ᴮ C := by
  rw [roundedCutCarrier_mem] at hC
  have hSub : G ≤ C ⊆ᴮ modelRationalNameCarrier B :=
    hC.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  apply bSet.subset_ext
  · apply cutSubset_of_checked (C := realizedCut w i) (le_top.trans (cutName_subset _))
    intro q
    rw [realizedCut_mem,openBit,inf_iSup_eq']
    apply iSup_le
    intro r
    have hAt := (le_bihimp_iff.mp (hBits r.val)).1
    have hTyped := hC.trans_eq (roundedCutCarrier_mem C).symm
    exact (le_inf inf_le_left hAt).trans (cut_down hTyped r.property)
  · apply cutSubset_of_checked hSub
    intro q
    rw [realizedCut_mem,openBit]
    have hh : G ≤ (rationalTag q ∈ᴮ C) ⟹
        (⨆ r : {r : ℚ // q < r}, rationalTag r.val ∈ᴮ C) :=
      hC.trans (inf_le_right.trans (iInf_le _ q))
    rw [← deduction] at hh
    refine (le_inf inf_le_left hh).trans ?_
    rw [inf_iSup_eq']
    exact iSup_le fun r => le_iSup_of_le r ((le_bihimp_iff.mp (hBits r.val)).2)

/-- A pinned-coordinate test puts the actual membership value of a
rational in the given named cut into the finite system. -/
def fixedCutConstraint (i : I) (C : bSet B) (q : ℚ) :
    FinitaryBooleanConstraint (I × ℚ) B where
  support := {(i,q)}
  value := fun w => bihimp (w (i,q)) (rationalTag q ∈ᴮ C)
  congr_on := by
    intro G a b h
    have he := h (i,q) (by simp)
    simp only [bihimp_eq']
    exact local_sup (local_inf he rfl) (local_inf (local_not he) rfl)

/-- Extract a bounded finitely additive family with arbitrary specified
coordinates equal to actual named law or score cuts. -/
theorem exists_bounded_additive_named_cuts_fixed {J : Type*} (index : J → I)
    (fixed : J → bSet B) (G : B)
    (hFixed : ∀ j, G ≤ fixed j ∈ᴮ roundedCutCarrier B)
    (hFin : ∀ F : Finset (BoundedCutTest I L A ⊕ (J × ℚ)),
      G ≤ ⨆ w : (I × ℚ) → B, ⨅ t : F,
        (Sum.elim BoundedCutTest.constraint
          (fun z => fixedCutConstraint (index z.1) (fixed z.1) z.2) t.val).value w) :
    ∃ C : I → bSet B, BoundedAdditiveCuts L A G C ∧
      ∀ j, G ≤ C (index j) =ᴮ fixed j := by
  let tests : BoundedCutTest I L A ⊕ (J × ℚ) → FinitaryBooleanConstraint (I × ℚ) B :=
    Sum.elim BoundedCutTest.constraint (fun z => fixedCutConstraint (index z.1) (fixed z.1) z.2)
  obtain ⟨w,hw⟩ := exists_boolean_assignment_of_finite tests G hFin
  refine ⟨realizedCut w,realizedCut_of_assignment G w (fun t => hw (.inl t)),?_⟩
  intro j
  exact realizedCut_eq_of_bits w _ _ (hFixed j) (fun q => hw (.inr (j,q)))

#print axioms exists_bounded_additive_named_cuts
#print axioms exists_bounded_additive_named_cuts_fixed

/-- The side conditions of order and addition can themselves be Boolean
values. This lets one enforce compatibility only on conditions where
two named events or two hypotheses agree. -/
structure GuardedCutSpec (I J : Type*) (B : Type) [NontrivialCompleteBooleanAlgebra B] where
  compareAt : I → I → B
  addAt : I → I → I → B
  addBelowAt : I → I → I → B
  fixedAt : J → B
  fixedCoordinate : J → I
  fixedValue : J → bSet B

inductive GuardedCutTest (I J : Type*) where
  | basic (t : BoundedCutTest I (fun _ _ => True) (fun _ _ _ => True))
  | sumBelow (i j k : I) (p q r : ℚ) (h : r < p+q)
  | fixed (j : J) (q : ℚ)

private def conditionCutConstraint (δ : B) (t : FinitaryBooleanConstraint (I × ℚ) B) :
    FinitaryBooleanConstraint (I × ℚ) B where
  support := t.support
  value w := δᶜ ⊔ t.value w
  congr_on G a b h := local_sup rfl (t.congr_on G a b h)

def GuardedCutTest.guard {J : Type*} (s : GuardedCutSpec I J B) : GuardedCutTest I J → B
  | .basic (.compare i j _ _) => s.compareAt i j
  | .basic (.addLow i j k _ _ _ _ _) => s.addAt i j k
  | .basic (.addHigh i j k _ _ _ _ _) => s.addAt i j k
  | .basic _ => ⊤
  | .sumBelow i j k _ _ _ _ => s.addBelowAt i j k
  | .fixed j _ => s.fixedAt j

def GuardedCutTest.raw {J : Type*} (s : GuardedCutSpec I J B) :
    GuardedCutTest I J → FinitaryBooleanConstraint (I × ℚ) B
  | .basic t => t.constraint
  | .sumBelow i j k p q r h => (BoundedCutTest.addLow i j k p q r trivial h :
      BoundedCutTest I (fun _ _ => True) (fun _ _ _ => True)).constraint
  | .fixed j q => fixedCutConstraint (s.fixedCoordinate j) (s.fixedValue j) q

def GuardedCutTest.constraint {J : Type*} (s : GuardedCutSpec I J B) (t : GuardedCutTest I J) :
    FinitaryBooleanConstraint (I × ℚ) B := conditionCutConstraint (t.guard s) (t.raw s)

structure GuardedCutSolution {J : Type*} (s : GuardedCutSpec I J B) (G : B) (C : I → bSet B) : Prop where
  typed : ∀ i, G ≤ C i ∈ᴮ roundedCutCarrier B
  nonnegative : ∀ i, G ≤ checkedCut 0 ⊆ᴮ C i
  bounded : ∀ i, G ≤ C i ⊆ᴮ checkedCut 1
  compare : ∀ i j, G ⊓ s.compareAt i j ≤ C i ⊆ᴮ C j
  add : ∀ i j k, G ⊓ s.addAt i j k ≤ addCut (C i) (C j) =ᴮ C k
  addBelow : ∀ i j k, G ⊓ s.addBelowAt i j k ≤ addCut (C i) (C j) ⊆ᴮ C k
  fixed : ∀ j, G ⊓ s.fixedAt j ≤ C (s.fixedCoordinate j) =ᴮ s.fixedValue j

private theorem realizedCut_sumBelow {G : B} (w : I × ℚ → B) (i j k : I)
    (hLow : ∀ p q r : ℚ, r < p+q → G ⊓ (w (i,p) ⊓ w (j,q)) ≤ w (k,r)) :
    G ≤ addCut (realizedCut w i) (realizedCut w j) ⊆ᴮ realizedCut w k := by
  apply cutSubset_of_checked (C := addCut (realizedCut w i) (realizedCut w j))
    (D := realizedCut w k) (le_top.trans (cutName_subset _))
  intro r
  rw [addCut_mem,realizedCut_mem,inf_iSup_eq']
  apply iSup_le
  intro pq
  simp only [realizedCut_mem]
  rcases pq with ⟨⟨p,q⟩,hpq⟩
  unfold openBit
  rw [iSup_inf_eq,inf_iSup_eq']
  apply iSup_le
  intro a
  rw [inf_iSup_eq',inf_iSup_eq']
  apply iSup_le
  intro b
  obtain ⟨r',hr,h'⟩ := exists_between
    (show r < a.val+b.val from hpq.trans (add_lt_add a.property b.property))
  exact (hLow a.val b.val r' h').trans (le_iSup_of_le ⟨r',hr⟩ le_rfl)

set_option maxHeartbeats 1550000 in
/-- Realize a compact family with condition-local comparisons, exact
sums and sum upper bounds, and pinned actual probability cuts. -/
theorem exists_guarded_cut_solution {J : Type*} (s : GuardedCutSpec I J B) (G : B)
    (hFixed : ∀ j, G ⊓ s.fixedAt j ≤ s.fixedValue j ∈ᴮ roundedCutCarrier B)
    (hFin : ∀ F : Finset (GuardedCutTest I J),
      G ≤ ⨆ w : (I × ℚ) → B, ⨅ t : F, (t.val.constraint s).value w) :
    ∃ C : I → bSet B, GuardedCutSolution s G C := by
  obtain ⟨w,hw⟩ := exists_boolean_assignment_of_finite (fun t : GuardedCutTest I J => t.constraint s) G hFin
  have hout (t : GuardedCutTest I J) : G ⊓ t.guard s ≤ (t.raw s).value w := by
    apply le_himp_iff.mp
    simpa only [GuardedCutTest.constraint,conditionCutConstraint,himp_eq,sup_comm] using hw t
  have hlo (i : I) (q : ℚ) (hq : q < 0) : G ≤ w (i,q) := by
    simpa only [GuardedCutTest.guard,GuardedCutTest.raw,BoundedCutTest.constraint,inf_top_eq] using
      hout (.basic (.low i q hq))
  have hhi (i : I) (q : ℚ) (hq : 1 < q) : G ≤ (w (i,q))ᶜ := by
    simpa only [GuardedCutTest.guard,GuardedCutTest.raw,BoundedCutTest.constraint,inf_top_eq] using
      hout (.basic (.high i q hq))
  have typed := realizedCut_bounded w hlo hhi
  refine ⟨realizedCut w,⟨fun i => (typed i).1,fun i => (typed i).2.1,fun i => (typed i).2.2,?_,?_,?_,?_⟩⟩
  · intro i j
    apply cutSubset_of_checked (C := realizedCut w i) (D := realizedCut w j) (le_top.trans (cutName_subset _))
    intro q
    simp only [realizedCut_mem,openBit]
    rw [inf_iSup_eq']
    apply iSup_le
    intro p
    apply le_iSup_of_le p
    apply le_himp_iff.mp
    simpa only [GuardedCutTest.guard,GuardedCutTest.raw,BoundedCutTest.constraint,himp_eq,sup_comm] using
      hout (.basic (.compare i j p.val trivial))
  · intro i j k
    apply realizedCut_add w (fun i q h => inf_le_left.trans (hlo i q h))
      (fun i q h => inf_le_left.trans (hhi i q h)) i j k
    · intro p q r h
      apply le_himp_iff.mp
      simpa only [GuardedCutTest.guard,GuardedCutTest.raw,BoundedCutTest.constraint,himp_eq,sup_comm] using
        hout (.basic (.addLow i j k p q r trivial h))
    · intro p q r h
      apply le_himp_iff.mp
      simpa only [GuardedCutTest.guard,GuardedCutTest.raw,BoundedCutTest.constraint,himp_eq,sup_comm] using
        hout (.basic (.addHigh i j k p q r trivial h))
  · intro i j k
    apply realizedCut_sumBelow w i j k
    intro p q r h
    apply le_himp_iff.mp
    simpa only [GuardedCutTest.guard,GuardedCutTest.raw,BoundedCutTest.constraint,himp_eq,sup_comm] using
      hout (.sumBelow i j k p q r h)
  · intro j
    exact realizedCut_eq_of_bits w _ _ (hFixed j) (fun q => hout (.fixed j q))

#print axioms exists_guarded_cut_solution

end A4CH

