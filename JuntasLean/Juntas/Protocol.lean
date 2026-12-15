import Juntas.Basic
import Mathlib.Data.Nat.Log

/-! Adaptive membership-query programs, with a worst-case bound on every path.
The constructors make the next point depend only on earlier answers. -/
namespace Juntas
open Finset

inductive Plan (ι α : Type) : ℕ → Type where
  | pure {q : ℕ} (a : α) : Plan ι α q
  | query {q : ℕ} (x : Cube ι) (k : Bool → Plan ι α q) : Plan ι α (q+1)

variable {ι α β : Type} {q m : ℕ}

def Plan.run : {q : ℕ} → Plan ι α q → (Cube ι → Bool) → α
  | _, .pure a, _ => a
  | _, .query x k, f => (k (f x)).run f

def Plan.runTape : {q : ℕ} → Plan ι α q → (Fin q → Bool) → α
  | _, .pure a, _ => a
  | _, .query _ k, t => (k (t 0)).runTape (fun i => t i.succ)

theorem Plan.tape_complete (p : Plan ι α q) (f : Cube ι → Bool) :
    ∃ t, p.runTape t = p.run f := by
  induction p with
  | pure _ => exact ⟨fun _ => false, rfl⟩
  | query x k ih =>
    obtain ⟨t, ht⟩ := ih (f x)
    refine ⟨Fin.cons (f x) t, ?_⟩
    simp [runTape, run, ht]

def Plan.bump : {q : ℕ} → Plan ι α q → Plan ι α (q+1)
  | _, .pure a => .pure a
  | _, .query x g => .query x (fun b => (g b).bump)

def Plan.pad (p : Plan ι α q) : (m : ℕ) → Plan ι α (q+m)
  | 0 => p
  | k+1 => (p.pad k).bump

@[simp] theorem Plan.run_bump (p : Plan ι α q) (f : Cube ι → Bool) :
    p.bump.run f = p.run f := by
  induction p with
  | pure _ => rfl
  | query x g ih => simp [bump,run,ih]

@[simp] theorem Plan.run_pad (p : Plan ι α q) (f : Cube ι → Bool) :
    (p.pad m).run f = p.run f := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [pad,run_bump,ih]

def Plan.bind (k : α → Plan ι β m) : {q : ℕ} → Plan ι α q → Plan ι β (m+q)
  | d, .pure a => (k a).pad d
  | _, .query x g => .query x (fun b => Plan.bind k (g b))

@[simp] theorem Plan.run_bind (p : Plan ι α q) (k : α → Plan ι β m) (f : Cube ι → Bool) :
    (Plan.bind k p).run f = (k (p.run f)).run f := by
  induction p with
  | pure => simp [Plan.bind, Plan.run]
  | query x g ih => simp [Plan.bind, Plan.run, ih]

theorem split_set [DecidableEq ι] {D : Finset ι} {k : ℕ} (h : D.card ≤ 2^(k+1)) :
    ∃ E ⊆ D, E.card ≤ 2^k ∧ (D \ E).card ≤ 2^k := by
  obtain ⟨E,hE,he⟩ := exists_subset_card_eq (min_le_right (2^k) D.card)
  refine ⟨E,hE,he.le.trans (min_le_left _ _),?_⟩
  rw [card_sdiff_of_subset hE]
  rw [pow_succ] at h
  omega

/-- One disagreeing pair exposes a relevant bit in its difference set.
The learner already knows the first label. -/
theorem bisect_plan [Nonempty ι] (q : ℕ) (D : Finset ι) (x y : Cube ι) (b : Bool)
    (hD : D.card ≤ 2^q) (hxy : ∀ i, i ∉ D → x i = y i) :
    ∃ p : Plan ι ι q, ∀ f : Cube ι → Bool, f x = b → f y ≠ b →
      p.run f ∈ D ∧ Relevant f (p.run f) := by
  classical
  induction q generalizing D x y with
  | zero =>
    by_cases h : D.Nonempty
    · obtain ⟨i,hi⟩ := h
      refine ⟨.pure i,fun f hx hy => ⟨hi,x,y,?_,?_⟩⟩
      · intro j hj
        exact hxy j fun hj' => hj (card_le_one.mp (by simpa using hD) j hj' i hi)
      · exact fun h => hy (h.symm.trans hx)
    · have h' : x = y := funext fun i => hxy i fun hi => h ⟨i,hi⟩
      exact ⟨.pure (Classical.arbitrary ι), fun _ hx hy => False.elim (hy (h' ▸ hx))⟩
  | succ q ih =>
    obtain ⟨E,hE,h1,h2⟩ := split_set hD
    let z : Cube ι := fun i => if i ∈ E then y i else x i
    obtain ⟨p,hp⟩ := ih E x z h1 (fun i hi => by simp [z,hi])
    obtain ⟨r,hr⟩ := ih (D \ E) z y h2 (by
      intro i hi
      by_cases he : i ∈ E
      · simp [z,he]
      · have h : i ∉ D := fun h => hi (mem_sdiff.mpr ⟨h,he⟩)
        simp [z,he,hxy i h])
    refine ⟨.query z (fun t => if t = b then r else p), ?_⟩
    intro f hx hy
    rw [Plan.run]
    by_cases hz : f z = b
    · rw [if_pos hz]
      exact ⟨sdiff_subset (hr f hz hy).1,(hr f hz hy).2⟩
    · rw [if_neg hz]
      exact ⟨hE (hp f hx hz).1,(hp f hx hz).2⟩

end Juntas
