import LeanPapers.DirectSums.OmegaOneNamedTags

/-! Closure and reflection for countably many operations on finite ordinal tuples. -/

open scoped Ordinal Cardinal Classical

noncomputable section
namespace LeanPapers.DirectSums.OmegaOne

def ListBelow (a : Ordinal.{0}) (l : List Node) : Prop :=
  ∀ x ∈ l, x.val < a

private def listTop : List Node → Ordinal.{0}
  | [] => 0
  | x :: xs => max x.val (listTop xs)

private theorem le_listTop (l : List Node) (x : Node) (hx : x ∈ l) : x.val ≤ listTop l := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact (ih hx').trans (le_max_right _ _)

private theorem listTop_lt {a : Ordinal.{0}} (h₀ : 0 < a) (l : List Node) (h : ListBelow a l) :
    listTop l < a := by
  induction l with
  | nil => exact h₀
  | cons x xs ih =>
    exact max_lt (h x (List.mem_cons_self)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem exists_above_finite_list {a : ℕ → Ordinal.{0}} (h₀ : 0 < iSup a)
    (l : List Node) (hl : ListBelow (iSup a) l) :
    ∃ n, ListBelow (a n) l := by
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp (listTop_lt h₀ l hl)
  exact ⟨n,fun x hx => (le_listTop l x hx).trans_lt hn⟩

private theorem exists_subtype_list (a : Ordinal.{0}) (l : List Node) (hl : ListBelow a l) :
    ∃ p : List (Below a), p.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨p,hp⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    exact ⟨⟨x,hl x List.mem_cons_self⟩ :: p,by simp [hp]⟩

private theorem succ_lt_Ω {a : Ordinal.{0}} (ha : a < Ω) : Order.succ a < Ω :=
  (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt ha

/-- There is a club of countable limit stages closed under any countable family
of operations on finite tuples of ordinals below `ω₁`. -/
theorem club_closed_under_finite_functions (F : ℕ → List Node → Node) :
    IsClub {a | ω ≤ a ∧ a < Ω ∧ ∀ i l, ListBelow a l → (F i l).val < a} := by
  have hE (a : Node) : ∃ f : ℕ → ℕ × List (Below a.val), Function.Surjective f := by
    letI := countableBelow a.property
    exact exists_surjective_nat _
  choose enumerate hEnum using hE
  let output (a : Node) (j : ℕ) : Ordinal.{0} :=
    (F (enumerate a j).1 ((enumerate a j).2.map Subtype.val)).val
  let bound (a : Node) : Ordinal.{0} := ⨆ j, Order.succ (output a j)
  have hBound (a : Node) : bound a < Ω :=
    Ordinal.iSup_sequence_lt_omega_one _ (fun j => succ_lt_Ω (F _ _).property)
  let next (a : Ordinal.{0}) : Ordinal.{0} :=
    if ha : a < Ω then max (Order.succ a) (bound ⟨a,ha⟩) else 0
  have hNextLt {a : Ordinal.{0}} (ha : a < Ω) : next a < Ω := by
    simp only [next,dif_pos ha]
    exact max_lt (succ_lt_Ω ha) (hBound _)
  have hNextGt {a : Ordinal.{0}} (ha : a < Ω) : a < next a := by
    simp only [next,dif_pos ha]
    exact (Order.lt_succ a).trans_le (le_max_left _ _)
  have hNextClosed {a : Ordinal.{0}} (ha : a < Ω) (i : ℕ) (l : List Node) (hl : ListBelow a l) :
      (F i l).val < next a := by
    obtain ⟨p,hp⟩ := exists_subtype_list a l hl
    obtain ⟨j,hj⟩ := hEnum ⟨a,ha⟩ (i,p)
    have hUp : Order.succ (output ⟨a,ha⟩ j) ≤ bound ⟨a,ha⟩ :=
      Ordinal.le_iSup (fun j => Order.succ (output ⟨a,ha⟩ j)) j
    have hEq : output ⟨a,ha⟩ j = (F i l).val := by simp only [output,hj,hp]
    simp only [next,dif_pos ha,← hEq]
    exact ((Order.lt_succ _).trans_le hUp).trans_le (le_max_right _ _)
  refine ⟨fun _ h => h.2.1,?_,?_⟩
  · intro a ha
    let seq : ℕ → Ordinal.{0} := Nat.rec (max (ω : Ordinal.{0}) a) (fun _ x => next x)
    have hSeq (n : ℕ) : seq n < Ω := by
      induction n with
      | zero => exact max_lt omega0_lt_Ω ha
      | succ n ih => exact hNextLt ih
    let δ := iSup seq
    have hω : ω ≤ δ := (le_max_left _ _).trans (Ordinal.le_iSup seq 0)
    have hδ : δ < Ω := Ordinal.iSup_sequence_lt_omega_one seq hSeq
    have haδ : a < δ := ((le_max_right _ _).trans_lt (hNextGt (hSeq 0))).trans_le
      (Ordinal.le_iSup seq 1)
    refine ⟨δ,⟨hω,hδ,fun i l hl => ?_⟩,haδ⟩
    obtain ⟨n,hn⟩ := exists_above_finite_list (Ordinal.omega0_pos.trans_le hω) l hl
    exact (hNextClosed (hSeq n) i l hn).trans_le (Ordinal.le_iSup seq (n+1))
  · intro a ha
    have hω : ω ≤ iSup a := (ha 0).1.trans (Ordinal.le_iSup a 0)
    refine ⟨hω,Ordinal.iSup_sequence_lt_omega_one a (fun n => (ha n).2.1),fun i l hl => ?_⟩
    obtain ⟨n,hn⟩ := exists_above_finite_list (Ordinal.omega0_pos.trans_le hω) l hl
    exact ((ha n).2.2 i l hn).trans_le (Ordinal.le_iSup a n)

/-- On a club, every true finite-tuple existential has a witness already in
the corresponding countable ordinal segment. No definability assumption on
the chosen global witness relation is needed. -/
theorem club_reflects_list_exists (R : ℕ → List Node → List Node → Prop) :
    ∃ C, IsClub C ∧ ∀ a ∈ C, ∀ i p, ListBelow a p →
      ((∃ q, R i p q) ↔ ∃ q, ListBelow a q ∧ R i p q) := by
  let witness (i : ℕ) (p : List Node) : List Node := if h : ∃ q, R i p q then h.choose else []
  let F (i : ℕ) (p : List Node) : Node :=
    ⟨listTop (witness i p),listTop_lt (Ordinal.omega0_pos.trans omega0_lt_Ω) _ (fun x _ => x.property)⟩
  refine ⟨_,club_closed_under_finite_functions F,fun a ha i p hp => ?_⟩
  constructor
  · intro h
    have hW : R i p (witness i p) := by
      simp only [witness,dif_pos h]
      exact h.choose_spec
    exact ⟨witness i p,fun x hx => (le_listTop _ x hx).trans_lt (ha.2.2 i p hp),hW⟩
  · rintro ⟨q,_,hq⟩
    exact ⟨q,hq⟩

end LeanPapers.DirectSums.OmegaOne
