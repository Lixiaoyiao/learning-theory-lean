import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete

/-! Countably many pair constraints with finite choices admit a measurable
assignment when their finite restrictions are feasible. -/

open MeasureTheory Set
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {Z A : Type*} [MeasurableSpace Z] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]

private def prefixExtends (C : Z → ℕ → ℕ → A → A → Prop)
    (z : Z) {k : ℕ} (p : Fin k → A) : Prop :=
  ∃ a : ℕ → A, (∀ i : Fin k, a i = p i) ∧ ∀ i j, C z i j (a i) (a j)

private def prefixFinite (C : Z → ℕ → ℕ → A → A → Prop)
    (z : Z) {k : ℕ} (p : Fin k → A) (N : ℕ) : Prop :=
  ∃ a : Fin (k+N) → A, (∀ i : Fin k, a (Fin.castLE (Nat.le_add_right k N) i) = p i) ∧
    ∀ i j : Fin (k+N), C z i j (a i) (a j)

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem prefixExtends_iff_forall_finite (C : Z → ℕ → ℕ → A → A → Prop)
    (z : Z) {k : ℕ} (p : Fin k → A) : prefixExtends C z p ↔ ∀ N, prefixFinite C z p N := by
  constructor
  · rintro ⟨a,ha,hC⟩ N
    exact ⟨fun i => a i,ha,fun i j => hC i j⟩
  · intro hF
    letI : TopologicalSpace A := ⊥
    letI : DiscreteTopology A := discreteTopology_bot A
    let T (N : ℕ) : Set (ℕ → A) := {a | (∀ i : Fin k, a i = p i) ∧
      ∀ i j : Fin (k+N), C z i j (a i) (a j)}
    have hClosed (N : ℕ) : IsClosed (T N) := by
      have hEval (i : ℕ) : Continuous (fun a : ℕ → A => a i) := continuous_apply i
      have he : T N = (⋂ i : Fin k, {a : ℕ → A | a i = p i}) ∩
          ⋂ i : Fin (k+N), ⋂ j : Fin (k+N), {a : ℕ → A | C z i j (a i) (a j)} := by
        ext a
        simp [T]
      rw [he]
      refine (isClosed_iInter (fun i : Fin k => isClosed_eq (hEval i) continuous_const)).inter ?_
      refine isClosed_iInter (fun i => isClosed_iInter (fun j => ?_))
      exact (isClosed_discrete {r : A × A | C z i j r.1 r.2}).preimage
        ((hEval i).prodMk (hEval j))
    have hFinite (s : Finset ℕ) : (⋂ N ∈ s, T N).Nonempty := by
      let M := s.sup id
      obtain ⟨u,hu,hU⟩ := hF M
      let a (i : ℕ) : A := if hi : i < k+M then u ⟨i,hi⟩ else Classical.choice ‹Nonempty A›
      have hP (i : Fin k) : a i = p i := by
        simp only [a,dif_pos (i.isLt.trans_le (Nat.le_add_right k M))]
        exact hu i
      refine ⟨a,?_⟩
      simp only [Set.mem_iInter]
      intro N hN
      have hNM : N ≤ M := Finset.le_sup (f := id) hN
      refine ⟨hP,fun i j => ?_⟩
      have hi : (i : ℕ) < k+M := i.isLt.trans_le (Nat.add_le_add_left hNM k)
      have hj : (j : ℕ) < k+M := j.isLt.trans_le (Nat.add_le_add_left hNM k)
      simp only [a,dif_pos hi,dif_pos hj]
      exact hU ⟨i,hi⟩ ⟨j,hj⟩
    obtain ⟨a,ha⟩ := CompactSpace.iInter_nonempty hClosed hFinite
    have hAll (N : ℕ) := Set.mem_iInter.mp ha N
    refine ⟨a,(hAll 0).1,fun i j => ?_⟩
    let N := max i j + 1
    exact (hAll N).2 ⟨i,by dsimp [N]; omega⟩ ⟨j,by dsimp [N]; omega⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem measurableSet_prefixExtends (C : Z → ℕ → ℕ → A → A → Prop)
    (hC : ∀ i j a b, MeasurableSet {z | C z i j a b})
    {k : ℕ} (p : Fin k → A) : MeasurableSet {z | prefixExtends C z p} := by
  have he : {z | prefixExtends C z p} = ⋂ N, ⋃ a : Fin (k+N) → A,
      ({z : Z | ∀ i : Fin k, a (Fin.castLE (Nat.le_add_right k N) i) = p i} ∩
        ⋂ i : Fin (k+N), ⋂ j : Fin (k+N), {z | C z i j (a i) (a j)}) := by
    ext z
    simp [prefixExtends_iff_forall_finite,prefixFinite]
  rw [he]
  exact MeasurableSet.iInter (fun N => MeasurableSet.iUnion (fun a =>
    (MeasurableSet.const _).inter (MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => hC i j _ _)))))

private def chooseTrue (v : A → Bool) : A :=
  if h : ∃ a, v a = true then Classical.choose h else Classical.choice ‹Nonempty A›

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem chooseTrue_spec {v : A → Bool} (h : ∃ a, v a = true) : v (chooseTrue v) = true := by
  rw [chooseTrue,dif_pos h]
  exact Classical.choose_spec h

private def nextChoice (C : Z → ℕ → ℕ → A → A → Prop) {k : ℕ}
    (z : Z) (p : Fin k → A) : A :=
  chooseTrue (fun a => decide (prefixExtends C z (Fin.snoc p a)))

private theorem measurable_nextChoice (C : Z → ℕ → ℕ → A → A → Prop)
    (hC : ∀ i j a b, MeasurableSet {z | C z i j a b}) (k : ℕ) :
    Measurable (fun q : Z × (Fin k → A) => nextChoice C q.1 q.2) := by
  apply measurable_from_prod_countable_left
  intro p
  apply (measurable_of_finite (chooseTrue (A := A))).comp
  exact measurable_pi_iff.mpr (fun a => Measurable.ite
    (measurableSet_prefixExtends C hC (Fin.snoc p a)) measurable_const measurable_const)

private def chosenPrefix (C : Z → ℕ → ℕ → A → A → Prop) (z : Z) : (k : ℕ) → Fin k → A
  | 0 => Fin.elim0
  | k+1 => Fin.snoc (chosenPrefix C z k) (nextChoice C z (chosenPrefix C z k))

private theorem chosenPrefix_measurable (C : Z → ℕ → ℕ → A → A → Prop)
    (hC : ∀ i j a b, MeasurableSet {z | C z i j a b}) (k : ℕ) :
    Measurable (fun z => chosenPrefix C z k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (measurable_of_finite (fun p : (Fin k → A) × A =>
      Fin.snoc (α := fun _ : Fin (k+1) => A) p.1 p.2)).comp
      (ih.prodMk ((measurable_nextChoice C hC k).comp (measurable_id.prodMk ih)))

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem chosenPrefix_extends (C : Z → ℕ → ℕ → A → A → Prop) (z : Z)
    (h : ∃ a : ℕ → A, ∀ i j, C z i j (a i) (a j)) (k : ℕ) :
    prefixExtends C z (chosenPrefix C z k) := by
  induction k with
  | zero =>
    obtain ⟨a,ha⟩ := h
    exact ⟨a,fun i => i.elim0,ha⟩
  | succ k ih =>
    let p := chosenPrefix C z k
    obtain ⟨a,hp,ha⟩ := ih
    have hE : prefixExtends C z (Fin.snoc p (a k)) := by
      refine ⟨a,fun i => ?_,ha⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        rfl
      · rw [Fin.snoc_castSucc]
        exact hp j
    have hb : ∃ b : A, (fun b => decide (prefixExtends C z (Fin.snoc p b))) b = true :=
      ⟨a k,decide_eq_true hE⟩
    have hTrue := chooseTrue_spec (v := fun b : A => decide (prefixExtends C z (Fin.snoc p b))) hb
    change prefixExtends C z (Fin.snoc p (nextChoice C z p))
    exact of_decide_eq_true hTrue

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem chosenPrefix_eq_choice (C : Z → ℕ → ℕ → A → A → Prop)
    (z : Z) (k : ℕ) (i : Fin k) :
    chosenPrefix C z k i = nextChoice C z (chosenPrefix C z i) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.snoc (α := fun _ : Fin (k+1) => A)
        (chosenPrefix C z k) (nextChoice C z (chosenPrefix C z k)) (Fin.last k) = _
      rw [Fin.snoc_last]
      rfl
    · change Fin.snoc (α := fun _ : Fin (k+1) => A)
        (chosenPrefix C z k) (nextChoice C z (chosenPrefix C z k)) j.castSucc = _
      rw [Fin.snoc_castSucc]
      exact ih j

/-- Measurable selection from finite restrictions of countably many pair
constraints. Every selected coordinate is finite-valued. -/
theorem exists_measurable_finiteChoice_of_finiteRestrictions
    (C : Z → ℕ → ℕ → A → A → Prop)
    (hC : ∀ i j a b, MeasurableSet {z | C z i j a b})
    (hFinite : ∀ z k, ∃ a : Fin k → A, ∀ i j : Fin k, C z i j (a i) (a j)) :
    ∃ select : Z → ℕ → A, Measurable select ∧ ∀ z i j, C z i j (select z i) (select z j) := by
  let select (z : Z) (i : ℕ) := nextChoice C z (chosenPrefix C z i)
  refine ⟨select,measurable_pi_iff.mpr (fun i => (measurable_nextChoice C hC i).comp
    (measurable_id.prodMk (chosenPrefix_measurable C hC i))),fun z i j => ?_⟩
  let empty : Fin 0 → A := Fin.elim0
  have hE : prefixExtends C z empty := (prefixExtends_iff_forall_finite C z empty).mpr (fun N => by
    obtain ⟨a,ha⟩ := hFinite z (0+N)
    exact ⟨a,fun i => i.elim0,ha⟩)
  obtain ⟨base,_,hBase⟩ := hE
  let k := max i j + 1
  obtain ⟨a,ha,hA⟩ := chosenPrefix_extends C z ⟨base,hBase⟩ k
  let ii : Fin k := ⟨i,by dsimp [k]; omega⟩
  let jj : Fin k := ⟨j,by dsimp [k]; omega⟩
  have hi : a i = select z i := (ha ii).trans (chosenPrefix_eq_choice C z k ii)
  have hj : a j = select z j := (ha jj).trans (chosenPrefix_eq_choice C z k jj)
  rw [← hi,← hj]
  exact hA i j

end LeanPapers.DirectSums.Risk
