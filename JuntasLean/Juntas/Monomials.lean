import Juntas.Degree
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-! Squarefree monomials and their binary evaluations. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

def monomial (B : Finset ι) (x : Cube ι) := decide (B ⊆ supp x)

theorem mono_true {B : Finset ι} {x : Cube ι} :
    monomial B x = true ↔ ∀ i ∈ B, x i = true := by
  simp only [monomial,decide_eq_true_eq,Finset.subset_iff,mem_supp]

theorem mono_diff (B : Finset ι) (i : ι) :
    diff i (monomial B) = if i ∈ B then monomial (B.erase i) else fun _ => false := by
  funext x
  by_cases hi : i ∈ B
  · have hx (y : Cube ι) : monomial B y = (y i && monomial (B.erase i) y) := by
      apply Bool.eq_iff_iff.mpr
      simp only [mono_true,Bool.and_eq_true]
      constructor
      · exact fun h => ⟨h i hi,fun j hj => h _ (mem_erase.mp hj).2⟩
      rintro ⟨h₁,h₂⟩ j hj
      by_cases he : j = i
      · exact he.symm ▸ h₁
      exact h₂ j (mem_erase.mpr ⟨he,hj⟩)
    have he : monomial (B.erase i) (flipBit i x) = monomial (B.erase i) x := by
      apply Bool.eq_iff_iff.mpr
      rw [mono_true,mono_true]
      exact forall_congr' fun j => forall_congr' fun hj => by rw [flipBit_other (mem_erase.mp hj).1]
    rw [if_pos hi,diff,hx,hx,he,flipBit_self]
    cases x i <;> cases monomial (B.erase i) x <;> rfl
  · have he : monomial B (flipBit i x) = monomial B x := by
      apply Bool.eq_iff_iff.mpr
      rw [mono_true,mono_true]
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [flipBit_other (show j ≠ i from fun h => hi (h ▸ hj))]
    simp [diff,hi,he]

theorem degree_mono {B : Finset ι} (h : B.card ≤ d) : Degree d (monomial B) := by
  induction d generalizing B with
  | zero =>
    have he := card_eq_zero.mp (by omega : B.card = 0)
    rw [Degree]
    simp [he,monomial]
  | succ d ih =>
    rw [Degree]
    intro i
    rw [mono_diff]
    split
    · rename_i hi
      exact ih (by rw [card_erase_of_mem hi]; omega)
    exact degree_const _ _

def monomials (ι : Type) [Fintype ι] (d : ℕ) : Family ι :=
  univ.filter (fun B => B.card ≤ d)

abbrev Coeff (ι : Type) [Fintype ι] (d : ℕ) := Cube (monomials ι d)

omit [DecidableEq ι] in
@[simp] theorem mem_monomials {B : Finset ι} :
    B ∈ monomials ι d ↔ B.card ≤ d := by simp [monomials]

def dimPoly (n d : ℕ) := ∑ j ∈ range (d+1), n.choose j

theorem dim_monomials (ι : Type) [Fintype ι] (d : ℕ) :
    (monomials ι d).card = dimPoly (Fintype.card ι) d := by
  have he : monomials ι d =
      (range (d+1)).biUnion (fun j => powersetCard j (univ : Finset ι)) := by
    ext B
    simp
  rw [he,card_biUnion]
  · simp only [dimPoly,card_powersetCard,card_univ]
  intro i _ j _ hij
  exact disjoint_left.mpr fun _ ha hb =>
    hij ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)

theorem card_coeff (ι : Type) [Fintype ι] (d : ℕ) :
    Fintype.card (Coeff ι d) = 2^dimPoly (Fintype.card ι) d := by
  unfold Coeff
  rw [cube_card,dim_monomials]

def features (d : ℕ) (x : Cube ι) : Coeff ι d := fun B => monomial B.val x
def evalPoly (c : Coeff ι d) (x : Cube ι) : Bool := parity c (features d x)

theorem poly_sign (c : Coeff ι d) (x : Cube ι) :
    signBit (evalPoly c x) = ∏ B ∈ supp c, signBit (monomial B.val x) := by
  rw [evalPoly,parity_sign]
  simp only [chi,← prod_filter]
  rfl

omit [Fintype ι] in
theorem degree_sum {α : Type} [DecidableEq α] (s : Finset α) (f : α → BoolFn ι)
    (g : BoolFn ι) (h : ∀ a ∈ s, Degree d (f a))
    (hg : ∀ x, signBit (g x) = ∏ a ∈ s, signBit (f a x)) : Degree d g := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    have he : g = fun _ => false := by
      funext x
      apply signBit_injective
      rw [hg, prod_empty]; rfl
    rw [he]
    exact degree_const _ _
  | insert a s ha ih =>
    have hd : Degree d (fun x => f a x ^^ g x) := by
      apply ih _ (fun b hb => h b (mem_insert_of_mem hb))
      intro x
      rw [signBit_xor,hg,prod_insert ha,← mul_assoc,← sq,signBit_sq,one_mul]
    simpa using (h a (mem_insert_self _ _)).add hd

theorem degree_poly (c : Coeff ι d) : Degree d (evalPoly c) :=
  degree_sum (supp c) (fun B => monomial B.val) _ (fun B _ =>
    degree_mono (mem_monomials.mp B.property)) (poly_sign c)


theorem evalPoly_add (a b : Coeff ι d) (x : Cube ι) :
    evalPoly (shift a b) x = (evalPoly a x ^^ evalPoly b x) := by
  rw [evalPoly,evalPoly,evalPoly,parity_symm,parity_shift,parity_symm a,parity_symm b]

def restrictPoly (c : Coeff ι d) : Coeff ι d := fun B => evalPoly c (mask B.val)

/-- At the first differing monomial, every other nonzero term vanishes. -/
theorem poly_nonzero {c : Coeff ι d} (hc : c ≠ zeros _) :
    ∃ B : ↥(monomials ι d), restrictPoly c B = true := by
  have hn : (supp c).Nonempty := card_pos.mp (Nat.pos_of_ne_zero ((wt_eq_zero c).not.mpr hc))
  obtain ⟨B,hB,hm⟩ := exists_min_image _ (fun A => A.val.card) hn
  refine ⟨B,signBit_injective ?_⟩
  rw [restrictPoly,poly_sign,prod_eq_single_of_mem B hB]
  · simp [monomial]
  intro A hA hne
  have ha : ¬ A.val ⊆ B.val := by
    intro hs
    exact hne (Subtype.ext (eq_of_subset_of_card_le hs (hm A hA)))
  simp [monomial,ha,signBit]

theorem restrictPoly_injective :
    Function.Injective (restrictPoly (ι := ι) (d := d)) := by
  intro a b h
  by_contra hn
  obtain ⟨B,hB⟩ := poly_nonzero ((shift_eq_zeros a b).not.mpr hn)
  have hh := congrFun h B
  unfold restrictPoly at hh hB
  rw [evalPoly_add,hh] at hB
  simp at hB

theorem poly_complete {f : BoolFn ι} (hf : Degree d f) : ∃! c : Coeff ι d, evalPoly c = f := by
  have hs := Finite.surjective_of_injective (f := restrictPoly (ι := ι) (d := d))
    restrictPoly_injective
  obtain ⟨c,hc⟩ := hs (fun B => f (mask B.val))
  have he : evalPoly c = f := by
    apply (degree_poly c).determined hf
    intro x hx
    have h := congrFun hc (⟨supp x,mem_monomials.mpr hx⟩ : ↥(monomials ι d))
    simpa [restrictPoly] using h
  refine ⟨c,he,fun a ha => restrictPoly_injective ?_⟩
  funext B
  simp [restrictPoly,ha,he]

end Juntas
