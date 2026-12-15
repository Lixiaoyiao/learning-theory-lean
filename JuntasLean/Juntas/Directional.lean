import Juntas.Degree

/-! Arbitrary-direction finite differences and affine substitution for
Boolean functions on a cube. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι α : Type} [DecidableEq ι] [DecidableEq α] [Fintype ι]
    {d : ℕ} {f g : BoolFn ι}

def derivative (v : Cube ι) (f : BoolFn ι) : BoolFn ι := fun x => f x ^^ f (shift x v)

omit [Fintype ι] in
theorem mask_insert {S : Finset ι} {i : ι} (hi : i ∉ S) :
    mask (insert i S) = shift (mask S) (unitBit i) := by
  funext j
  by_cases h : j = i
  · subst j; simp [mask,unitBit,shift,hi]
  simp [mask,unitBit,shift,h]

omit [Fintype ι] in
@[simp] theorem mask_empty : mask (∅ : Finset ι) = zeros _ := by
  funext i; simp [mask,zeros]

theorem Degree.translate (h : Degree d f) (v : Cube ι) :
    Degree d (fun x => f (shift x v)) := by
  rw [← mask_supp v]
  generalize supp v = S
  induction S using Finset.induction_on with
  | empty => simpa using h
  | insert i S hi ih =>
    have he (x) : shift x (mask (insert i S)) = shift (flipBit i x) (mask S) := by
      rw [mask_insert hi,shift_comm (mask S),← shift_assoc]; rfl
    simp_rw [he]
    exact ih.flip i

theorem Degree.deriv (h : Degree (d+1) f) (v : Cube ι) : Degree d (derivative v f) := by
  rw [← mask_supp v]
  generalize supp v = S
  induction S using Finset.induction_on with
  | empty =>
    have he : derivative (mask (∅ : Finset ι)) f = fun _ => false := by
      funext x; simp [derivative]
    rw [he]
    exact degree_const _ _
  | insert i S hi ih =>
    rw [Degree] at h
    have he : derivative (mask (insert i S)) f =
        fun x => derivative (mask S) f x ^^ diff i f (shift x (mask S)) := by
      funext x
      simp only [derivative,diff,mask_insert hi,flipBit,← shift_assoc]
      cases f x <;> cases f (shift x (mask S)) <;>
        cases f (shift (shift x (mask S)) (unitBit i)) <;> rfl
    rw [he]
    exact ih.add ((h i).translate _)

theorem Degree.substitute (h : Degree d f) (L : Cube α → Cube ι)
    (hL : ∀ i, ∃ v, ∀ x, L (flipBit i x) = shift (L x) v) :
    Degree d (f ∘ L) := by
  induction d generalizing f with
  | zero =>
    rw [Degree] at h ⊢
    exact fun _ _ => h _ _
  | succ d ih =>
    rw [Degree]
    intro i
    obtain ⟨v,hv⟩ := hL i
    have he : diff i (f ∘ L) = derivative v f ∘ L := by
      funext x; simp [diff,derivative,hv]
    rw [he]
    exact ih (h.deriv v)

omit [Fintype ι] in
theorem invariant_span {K : Type} [AddCommGroup K] (S : Finset ι)
    (v : ι → K) (q : K → Bool)
    (h : ∀ i ∈ S, ∀ x, q (x + v i) = q x) :
    ∀ x, q (x + ∑ i ∈ S, v i) = q x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    intro x
    rw [sum_insert hi,← add_assoc,ih (fun j hj => h j (mem_insert_of_mem hj)),
      h i (mem_insert_self _ _)]

end Juntas
