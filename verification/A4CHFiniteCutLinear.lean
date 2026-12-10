import A4CHNamedCutAlgebra

/-! Use finite sums of names modulo equality on one Boolean condition.
The results return to the actual named cuts used by the probability graphs. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def cutRepresentatives (Γ : B) := {x : bSet B // Γ ≤ x ∈ᴮ roundedCutCarrier B}

private def cutSetoid (Γ : B) : Setoid (cutRepresentatives Γ) where
  r x y := Γ ≤ x.val =ᴮ y.val
  iseqv := ⟨fun _ => bSet.bv_refl, fun h => bSet.bv_symm h, fun h g => bSet.bv_trans h g⟩

private def LocalCut (Γ : B) := Quotient (cutSetoid Γ)

private def localCut {Γ : B} (x : bSet B) (hx : Γ ≤ x ∈ᴮ roundedCutCarrier B) : LocalCut Γ :=
  Quotient.mk (cutSetoid Γ) ⟨x,hx⟩

private theorem localCut_eq {Γ : B} {x y : bSet B} {hx : Γ ≤ x ∈ᴮ roundedCutCarrier B}
    {hy : Γ ≤ y ∈ᴮ roundedCutCarrier B} (h : Γ ≤ x =ᴮ y) : localCut x hx = localCut y hy :=
  Quotient.sound h

private theorem localCut_forces_eq {Γ : B} {x y : bSet B} {hx : Γ ≤ x ∈ᴮ roundedCutCarrier B}
    {hy : Γ ≤ y ∈ᴮ roundedCutCarrier B} (h : localCut x hx = localCut y hy) : Γ ≤ x =ᴮ y :=
  Quotient.exact h

private def localZero (Γ : B) : LocalCut Γ :=
  localCut (checkedCut 0) (le_top.trans (checkedCut_typed _))

private def localAdd {Γ : B} (x y : LocalCut Γ) : LocalCut Γ :=
  Quotient.liftOn₂ x y (fun a b => localCut (addCut a.val b.val) (addCut_typed a.property b.property))
    (fun _ _ _ _ h g => localCut_eq (addCut_congr h g))

private def localNsmul {Γ : B} : ℕ → LocalCut Γ → LocalCut Γ
  | 0, _ => localZero Γ
  | n+1, x => localAdd (localNsmul n x) x

private instance (Γ : B) : AddCommMonoid (LocalCut Γ) where
  zero := localZero Γ
  add := localAdd
  zero_add x := Quotient.inductionOn x (fun a => localCut_eq (addCut_zero_left a.property))
  add_zero x := Quotient.inductionOn x (fun a => localCut_eq (addCut_zero_right a.property))
  add_comm x y := Quotient.inductionOn₂ x y (fun a b => localCut_eq (le_top.trans (addCut_comm a.val b.val)))
  add_assoc x y z := Quotient.inductionOn₃ x y z
    (fun a b c => localCut_eq (le_top.trans (addCut_assoc a.val b.val c.val)))
  nsmul := localNsmul
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

private def localScale {Γ : B} (w : ℚ) (x : LocalCut Γ) : LocalCut Γ :=
  Quotient.liftOn x (fun a => localCut (scaleCut w a.val) (scaleCut_typed w a.property))
    (fun _ _ h => localCut_eq (scaleCut_congr w h))

private def localScaleHom {Γ : B} (a : ℚ) (ha : 0 ≤ a) : LocalCut Γ →+ LocalCut Γ where
  toFun := localScale a
  map_zero' := localCut_eq (le_top.trans ((scaleCut_checked (B := B) a 0 ha).trans_eq (by rw [mul_zero])))
  map_add' x y := Quotient.inductionOn₂ x y
    (fun u v => localCut_eq (le_top.trans (scaleCut_add_nonneg a ha u.val v.val)))

private theorem localScale_add_scalar {Γ : B} {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : LocalCut Γ) :
    localScale (a+b) x = localScale a x + localScale b x :=
  Quotient.inductionOn x (fun u => localCut_eq (scaleCut_add_scalar a b ha hb u.property))

private theorem localScale_mul {Γ : B} {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : LocalCut Γ) :
    localScale a (localScale b x) = localScale (a*b) x :=
  Quotient.inductionOn x (fun u => localCut_eq (le_top.trans (scaleCut_mul a b ha hb u.val)))

private theorem localScale_zero {Γ : B} (x : LocalCut Γ) : localScale 0 x = 0 := by
  refine Quotient.inductionOn x (fun a => ?_)
  change localCut (scaleCut 0 a.val) (scaleCut_typed 0 a.property) = localZero Γ
  simp only [scaleCut,lt_irrefl,if_false,localZero]

private theorem localScale_one {Γ : B} (x : LocalCut Γ) : localScale 1 x = x :=
  Quotient.inductionOn x (fun a => localCut_eq (scaleCut_one a.property))

private theorem localScale_sum_scalar {Γ : B} {F : Type} (S : Finset F) (w : F → ℚ)
    (hw : ∀ i, 0 ≤ w i) (x : LocalCut Γ) :
    localScale (∑ i ∈ S, w i) x = ∑ i ∈ S, localScale (w i) x := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,localScale_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,
      localScale_add_scalar (hw a) (Finset.sum_nonneg (fun i _ => hw i)),ih]

private theorem localCut_sum {Γ : B} (n : ℕ) (C : Fin n → bSet B)
    (hC : ∀ i, Γ ≤ C i ∈ᴮ roundedCutCarrier B) :
    localCut (finiteCutSum n C) (finiteCutSum_typed n C hC) =
      ∑ i, localCut (C i) (hC i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change localCut (C 0) (hC 0) +
      localCut (finiteCutSum n (C ∘ Fin.succ)) (finiteCutSum_typed n (C ∘ Fin.succ) (fun i => hC i.succ)) = _
    exact congrArg (localCut (C 0) (hC 0) + ·) (ih (C ∘ Fin.succ) (fun i => hC i.succ))

private theorem localCut_weighted {Γ : B} {F : Type} [Fintype F] (w : F → ℚ) (C : F → bSet B)
    (hC : ∀ i, Γ ≤ C i ∈ᴮ roundedCutCarrier B) :
    localCut (finiteWeightedCut w C) (finiteWeightedCut_typed w C hC) =
      ∑ i, localScale (w i) (localCut (C i) (hC i)) := by
  let e := (Fintype.equivFin F).symm
  let f (i : Fin (Fintype.card F)) := scaleCut (w (e i)) (C (e i))
  have hf (i : Fin (Fintype.card F)) : Γ ≤ f i ∈ᴮ roundedCutCarrier B :=
    scaleCut_typed _ (hC (e i))
  change localCut (finiteCutSum (Fintype.card F) f) (finiteCutSum_typed _ f hf) = _
  exact (localCut_sum _ f hf).trans (Equiv.sum_comp e (fun i => localScale (w i) (localCut (C i) (hC i))))

/-- Swap named finite expectations when the ground coefficient matrix
changes the order of the two finite sums. -/
theorem finiteWeightedCut_compose {I J : Type} [Fintype I] [Fintype J] {Γ : B}
    (w : I → ℚ) (v : I → J → ℚ) (C : J → bSet B)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i j, 0 ≤ v i j) (hC : ∀ j, Γ ≤ C j ∈ᴮ roundedCutCarrier B) :
    Γ ≤ finiteWeightedCut w (fun i => finiteWeightedCut (v i) C) =ᴮ
      finiteWeightedCut (fun j => ∑ i, w i * v i j) C := by
  apply localCut_forces_eq
    (hx := finiteWeightedCut_typed _ _ (fun i => finiteWeightedCut_typed (v i) C hC))
    (hy := finiteWeightedCut_typed _ _ hC)
  let M (j : J) := localCut (C j) (hC j)
  calc
    _ = ∑ i, localScale (w i) (localCut (finiteWeightedCut (v i) C) (finiteWeightedCut_typed (v i) C hC)) :=
      localCut_weighted w (fun i => finiteWeightedCut (v i) C) (fun i => finiteWeightedCut_typed (v i) C hC)
    _ = ∑ i, localScale (w i) (∑ j, localScale (v i j) (M j)) :=
      Finset.sum_congr rfl (fun i _ => congrArg (localScale (w i)) (localCut_weighted (v i) C hC))
    _ =
        ∑ i, ∑ j, localScale (w i) (localScale (v i j) (M j)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact map_sum (localScaleHom (w i) (hw i)) _ _
    _ = ∑ i, ∑ j, localScale (w i * v i j) (M j) := by
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => localScale_mul (hw i) (hv i j) _))
    _ = ∑ j, ∑ i, localScale (w i * v i j) (M j) := Finset.sum_comm
    _ = ∑ j, localScale (∑ i, w i * v i j) (M j) :=
      Finset.sum_congr rfl (fun j _ => (localScale_sum_scalar Finset.univ _ (fun i => mul_nonneg (hw i) (hv i j)) _).symm)
    _ = _ := (localCut_weighted (fun j => ∑ i, w i * v i j) C hC).symm

theorem finiteWeightedCut_add {F : Type} [Fintype F] {Γ : B} (w : F → ℚ) (C D : F → bSet B)
    (hw : ∀ i, 0 ≤ w i) (hC : ∀ i, Γ ≤ C i ∈ᴮ roundedCutCarrier B)
    (hD : ∀ i, Γ ≤ D i ∈ᴮ roundedCutCarrier B) :
    Γ ≤ finiteWeightedCut w (fun i => addCut (C i) (D i)) =ᴮ
      addCut (finiteWeightedCut w C) (finiteWeightedCut w D) := by
  have h' (i : F) := addCut_typed (hC i) (hD i)
  apply localCut_forces_eq (hx := finiteWeightedCut_typed _ _ h')
    (hy := addCut_typed (finiteWeightedCut_typed _ _ hC) (finiteWeightedCut_typed _ _ hD))
  change localCut _ (finiteWeightedCut_typed _ _ h') =
    localCut _ (finiteWeightedCut_typed _ _ hC) + localCut _ (finiteWeightedCut_typed _ _ hD)
  rw [localCut_weighted,localCut_weighted,localCut_weighted,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (localScaleHom (w i) (hw i)).map_add (localCut (C i) (hC i)) (localCut (D i) (hD i))

theorem finiteWeightedCut_const {F : Type} [Fintype F] {Γ : B} (w : F → ℚ) (C : bSet B)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1) (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B) :
    Γ ≤ finiteWeightedCut w (fun _ => C) =ᴮ C := by
  apply localCut_forces_eq (hx := finiteWeightedCut_typed _ _ (fun _ => hC)) (hy := hC)
  refine (localCut_weighted w (fun _ => C) (fun _ => hC)).trans ?_
  calc
    _ = localScale (∑ i, w i) (localCut C hC) :=
      (localScale_sum_scalar Finset.univ w hw (localCut C hC)).symm
    _ = _ := by rw [hW,localScale_one]

#print axioms finiteWeightedCut_compose
#print axioms finiteWeightedCut_add
#print axioms finiteWeightedCut_const

/-- The left-to-right stream of weighted cells gives the same named cut
as the finite weighted sum, independently of the finite enumeration. -/
def weightedCutTailFold (w : ℕ → ℚ) (C : ℕ → bSet B) : ℕ → bSet B
  | 0 => checkedCut 0
  | n+1 => addCut (weightedCutTailFold w C n) (scaleCut (w n) (C n))

theorem weightedCutTailFold_typed {Γ : B} (w : ℕ → ℚ) (C : ℕ → bSet B)
    (n : ℕ) (hC : ∀ j < n, Γ ≤ C j ∈ᴮ roundedCutCarrier B) :
    Γ ≤ weightedCutTailFold w C n ∈ᴮ roundedCutCarrier B := by
  induction n with
  | zero => exact le_top.trans (checkedCut_typed 0)
  | succ n ih =>
    exact addCut_typed (ih (fun j hj => hC j (by omega))) (scaleCut_typed _ (hC n (by omega)))

theorem finiteWeightedCut_fin_tailFold {Γ : B} (w : ℕ → ℚ) (C : ℕ → bSet B)
    (n : ℕ) (hC : ∀ j < n, Γ ≤ C j ∈ᴮ roundedCutCarrier B) :
    Γ ≤ finiteWeightedCut (fun j : Fin n => w j.val) (fun j => C j.val) =ᴮ
      weightedCutTailFold w C n := by
  have ht := weightedCutTailFold_typed w C n hC
  have he : localCut (weightedCutTailFold w C n) ht =
      ∑ j : Fin n, localScale (w j.val) (localCut (C j.val) (hC j.val j.isLt)) := by
    induction n with
    | zero => simp only [Finset.univ_eq_empty,Finset.sum_empty]; rfl
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      let hPrev := weightedCutTailFold_typed w C n (fun j hj => hC j (by omega))
      change localCut (weightedCutTailFold w C n) hPrev + localScale (w n)
        (localCut (C n) (hC n (by omega))) = _
      exact congrArg (· + localScale (w n) (localCut (C n) (hC n (by omega))))
        (ih (fun j hj => hC j (by omega)) hPrev)
  exact localCut_forces_eq ((localCut_weighted (fun j : Fin n => w j.val) (fun j => C j.val)
    (fun j => hC j.val j.isLt)).trans he.symm)

theorem finiteWeightedCut_fin_const_weight {Γ : B} (n : ℕ) (a : ℚ) (C : Fin n → bSet B)
    (ha : 0 ≤ a) (hC : ∀ j, Γ ≤ C j ∈ᴮ roundedCutCarrier B) :
    Γ ≤ finiteWeightedCut (fun _ => a) C =ᴮ scaleCut a (finiteCutSum n C) := by
  apply localCut_forces_eq (hx := finiteWeightedCut_typed _ _ hC)
    (hy := scaleCut_typed a (finiteCutSum_typed n C hC))
  change localCut _ (finiteWeightedCut_typed _ _ hC) =
    localScale a (localCut _ (finiteCutSum_typed n C hC))
  rw [localCut_weighted,localCut_sum]
  exact (map_sum (localScaleHom (Γ := Γ) a ha) (fun i : Fin n => localCut (C i) (hC i)) Finset.univ).symm

theorem finiteWeightedCut_uniform {I : Type} [Fintype I] {Γ : B}
    (a : ℚ) (C : I → bSet B) (ha : 0 ≤ a) (hC : ∀ i, Γ ≤ C i ∈ᴮ roundedCutCarrier B) :
    Γ ≤ finiteWeightedCut (fun _ => a) C =ᴮ scaleCut a (finiteWeightedCut (fun _ => 1) C) := by
  apply localCut_forces_eq (hx := finiteWeightedCut_typed _ _ hC)
    (hy := scaleCut_typed a (finiteWeightedCut_typed _ _ hC))
  change localCut _ (finiteWeightedCut_typed _ _ hC) =
    localScale a (localCut _ (finiteWeightedCut_typed (fun _ => 1) C hC))
  rw [localCut_weighted,localCut_weighted]
  simp only [localScale_one]
  exact (map_sum (localScaleHom (Γ := Γ) a ha) (fun i => localCut (C i) (hC i)) Finset.univ).symm
#print axioms finiteWeightedCut_fin_tailFold
end A4CH



