import Juntas.Selection

/-! A nonzero function survives a run of consecutive powers of two
using at most one additional negative sign. This also covers words
whose designated position has already been integrated. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Arithmetic
variable {α G : Type} [DecidableEq α] [Fintype α] [AddCommGroup G]
    (v : α → G) (F : G → ℝ)
    {S T : Finset α}

def Invariant (f : G → ℝ) (g : G) := ∀ y, f (g+y) = f y

omit [DecidableEq α] [Fintype α] in
theorem Invariant.twice {f : G → ℝ} {g : G} (h : Invariant f g) :
    Invariant f (g+g) := fun y => by rw [add_assoc,h _,h _]

theorem doubling_step (i : α) (ht : T ⊆ S) (h : select v F S T ≠ 0) (d : ℕ)
    (h0 : d = 0 → Invariant (select v F S T) (v i)) :
    ∃ U e, T ⊆ U ∧ U ⊆ insert i S ∧ U.card + e ≤ T.card + d ∧
      select v F (insert i S) U ≠ 0 ∧
      (e = 0 → Invariant (select v F (insert i S) U) (v i + v i)) := by
  by_cases hi : i ∈ S
  · rw [insert_eq_of_mem hi]
    exact ⟨T,d,Subset.refl _,ht,le_rfl,h,fun he => (h0 he).twice⟩
  have ha (y) : 2 * select v F (insert i S) T y =
      select v F S T y + select v F S T (v i + y) := by
    simpa [chooseBit,signBit] using select_step v F hi ht false y
  have keep (he : d = 0) : select v F (insert i S) T = select v F S T := by
    funext y
    have hh := ha y
    rw [h0 he y] at hh
    linarith
  by_cases hn : select v F (insert i S) T = 0
  · have hd : d ≠ 0 := fun he => h ((keep he).symm.trans hn)
    have hanti (y) : select v F S T (v i+y) = - select v F S T y := by
      have hh := ha y
      rw [hn,Pi.zero_apply] at hh
      linarith
    have he : select v F (insert i S) (insert i T) = select v F S T := by
      funext y
      have hh := select_step v F hi ht true y
      simp only [chooseBit,if_true,signBit,neg_one_mul,hanti,neg_neg] at hh
      linarith
    refine ⟨insert i T,0,subset_insert _ _,insert_subset_insert _ ht,?_,?_,?_⟩
    · rw [card_insert_of_notMem (fun hi' => hi (ht hi'))]
      omega
    · rw [he]; exact h
    intro _
    rw [he]
    exact fun y => by rw [add_assoc,hanti,hanti,neg_neg]
  refine ⟨T,d,Subset.refl _,ht.trans (subset_insert _ _),le_rfl,hn,fun he => ?_⟩
  rw [keep he]
  exact (h0 he).twice

def wordSet {b : ℕ} (p : Fin b → α) := univ.image p

omit [Fintype α] in
theorem wordSet_succ {b : ℕ} (p : Fin (b+1) → α) :
    wordSet p = insert (p 0) (wordSet (fun j : Fin b => p j.succ)) := by
  ext i
  simp only [wordSet,mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨j,rfl⟩
    cases j using Fin.cases with
    | zero => exact .inl rfl
    | succ j => exact .inr ⟨j,rfl⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨0,rfl⟩
  exact ⟨j.succ,rfl⟩

theorem double_word {b : ℕ} (p : Fin b → α) (g : G)
    (hg : ∀ j, v (p j) = 2^j.val • g) (ht : T ⊆ S)
    (h : select v F S T ≠ 0) (d : ℕ)
    (h0 : d = 0 → Invariant (select v F S T) g) :
    ∃ U, T ⊆ U ∧ U ⊆ S ∪ wordSet p ∧ U.card ≤ T.card + d ∧
      select v F (S ∪ wordSet p) U ≠ 0 := by
  induction b generalizing S T d g with
  | zero =>
    simp only [wordSet,Finset.univ_eq_empty,Finset.image_empty,union_empty]
    exact ⟨T,Subset.refl _,ht,Nat.le_add_right _ _,h⟩
  | succ b ih =>
    have he : v (p 0) = g := by simpa using hg 0
    obtain ⟨U,e,h₁,h₂,h₃,h₄,h₅⟩ := doubling_step v F (p 0) ht h d (by rw [he]; exact h0)
    rw [he] at h₅
    have hd (i : Fin b) : v (p i.succ) = 2^i.val • (g+g) := by
      rw [hg,Fin.val_succ,pow_succ,mul_smul,two_smul]
    obtain ⟨R,hr,hs,hc,hn⟩ := ih (fun j => p j.succ) _ hd h₂ h₄ e h₅
    rw [wordSet_succ,union_insert,← insert_union]
    exact ⟨R,h₁.trans hr,hs,hc.trans h₃,hn⟩

end Juntas.Arithmetic
