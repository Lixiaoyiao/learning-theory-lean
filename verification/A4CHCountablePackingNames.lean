import A4CHFinitePackingNames

/-! A checked countable list covering a named set yields an actual
internal injection into omega by least occurrence. -/

open Lattice
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def checkedMatch (F : ℕ → bSet B) (x i : bSet B) : B :=
  ⨆ n : ℕ, (i =ᴮ bSet.of_nat n) ⊓ (x =ᴮ F n)

private theorem checkedMatch_ext_index (F : ℕ → bSet B) (x : bSet B) : bSet.B_ext (checkedMatch F x) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)

private theorem checkedMatch_ext_value (F : ℕ → bSet B) (i : bSet B) :
    bSet.B_ext (fun x => checkedMatch F x i) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left)

private theorem checkedMatch_index_unique {Γ : B} {F : ℕ → bSet B} {x y i : bSet B}
    (hx : Γ ≤ checkedMatch F x i) (hy : Γ ≤ checkedMatch F y i) : Γ ≤ x =ᴮ y := by
  refine (le_inf hx hy).trans ?_
  unfold checkedMatch
  rw [iSup_inf_eq']
  apply iSup_le
  intro n
  rw [inf_iSup_eq']
  apply iSup_le
  intro m
  by_cases h : n = m
  · subst m
    exact bSet.bv_trans (inf_le_left.trans inf_le_right) (bSet.bv_symm (inf_le_right.trans inf_le_right))
  · let Δ := ((i =ᴮ bSet.of_nat n) ⊓ (x =ᴮ F n)) ⊓ ((i =ᴮ bSet.of_nat m) ⊓ (y =ᴮ F m))
    have he : Δ ≤ (bSet.of_nat n : bSet B) =ᴮ bSet.of_nat m := bSet.bv_trans (bSet.bv_symm (inf_le_left.trans inf_le_left))
      (inf_le_right.trans inf_le_left)
    rw [bSet.of_nat_inj' h] at he
    exact he.trans bot_le

theorem injects_into_omega_of_checked_cover {Γ : B} {A : bSet B} (F : ℕ → bSet B)
    (hCover : Γ ≤ ⨅ x : bSet B, (x ∈ᴮ A) ⟹ ⨆ k : ℕ, (x =ᴮ F k)) :
    Γ ≤ bSet.injects_into A bSet.omega := by
  let Ω : bSet B := bSet.omega
  let P (x i : bSet B) := earliestValue Ω (checkedMatch F x) i
  let G := namedPairRelation A Ω P
  have hPV (i : bSet B) : bSet.B_ext (fun x => P x i) :=
    bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const (checkedMatch_ext_value F i))
      (bSet.B_ext_iInf (h := fun j => bSet.B_ext_imp
        (h₁ := bSet.B_ext_inf bSet.B_ext_const (checkedMatch_ext_value F j)) (h₂ := bSet.B_ext_const)))
  have hPI (x : bSet B) : bSet.B_ext (P x) := earliestValue_ext Ω (checkedMatch_ext_index F x)
  have hMem (x i : bSet B) : (bSet.pair x i ∈ᴮ G) =
      ((x ∈ᴮ A) ⊓ (i ∈ᴮ Ω)) ⊓ P x i :=
    namedPairRelation_mem A Ω P hPV hPI x i
  apply le_iSup_of_le G
  refine le_inf (le_inf ?_ ?_) ?_
  · apply le_iInf
    intro a
    apply le_iInf
    intro b
    apply le_iInf
    intro x
    apply le_iInf
    intro y
    rw [← deduction,← deduction,hMem,hMem]
    let Δ := (Γ ⊓ ((((a ∈ᴮ A) ⊓ (x ∈ᴮ Ω)) ⊓ P a x) ⊓ (((b ∈ᴮ A) ⊓ (y ∈ᴮ Ω)) ⊓ P b y))) ⊓ (a =ᴮ b)
    change Δ ≤ x =ᴮ y
    have hX : Δ ≤ P a x := inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
    have hY : Δ ≤ P a y :=
      (le_inf (bSet.bv_symm inf_le_right) (inf_le_left.trans (inf_le_right.trans
        (inf_le_right.trans inf_le_right)))).trans (hPV y b a)
    exact earliestValue_unique bSet.Ord_omega hX hY
  · apply le_iInf
    intro x
    rw [← deduction]
    let Δ := Γ ⊓ (x ∈ᴮ A)
    have hN : Δ ≤ ⨆ k : ℕ, (x =ᴮ F k) :=
      (le_inf (inf_le_left.trans (hCover.trans (iInf_le _ x))) inf_le_right).trans bv_imp_elim
    have hEx : Δ ≤ ⨆ i : bSet B, (i ∈ᴮ Ω) ⊓ checkedMatch F x i := hN.trans (iSup_le fun k =>
      le_iSup_of_le (bSet.of_nat k) (le_inf bSet.of_nat_mem_omega (le_iSup_of_le k (le_inf bSet.bv_refl le_rfl))))
    have hp : Δ ≤ ⨆ i : bSet B, P x i := earliestValue_exists (checkedMatch F x) (checkedMatch_ext_index F x)
      (bSet.Ord_omega.trans (inf_le_left.trans inf_le_right)) hEx
    refine (le_inf le_rfl hp).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    apply le_iSup_of_le i
    rw [hMem]
    have hI := (inf_le_right.trans (inf_le_left.trans inf_le_left) : Δ ⊓ P x i ≤ i ∈ᴮ Ω)
    exact le_inf hI (le_inf (le_inf (inf_le_left.trans inf_le_right) hI) inf_le_right)
  · apply le_iInf
    intro a
    apply le_iInf
    intro b
    apply le_iInf
    intro x
    apply le_iInf
    intro y
    rw [← deduction,hMem,hMem]
    let Δ := Γ ⊓ (((((a ∈ᴮ A) ⊓ (x ∈ᴮ Ω)) ⊓ P a x) ⊓ (((b ∈ᴮ A) ⊓ (y ∈ᴮ Ω)) ⊓ P b y)) ⊓ (x =ᴮ y))
    change Δ ≤ a =ᴮ b
    have hX : Δ ≤ checkedMatch F a x :=
      inf_le_right.trans (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))))
    have hY : Δ ≤ checkedMatch F b y :=
      inf_le_right.trans (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))))
    exact checkedMatch_index_unique hX
      ((le_inf (bSet.bv_symm (inf_le_right.trans inf_le_right)) hY).trans (checkedMatch_ext_index F b y x))

/-- Countably many layers with finite packing bounds cover a named set
by one internal countable list. -/
theorem injects_into_omega_of_countable_finite_packing {Γ : B} {A : bSet B}
    (layer : ℕ → bSet B) (cap : ℕ → ℕ) (hCap : ∀ k, Γ ≤ namedPackingSizeBound (layer k) (cap k))
    (hCover : Γ ≤ ⨅ x : bSet B, (x ∈ᴮ A) ⟹ ⨆ k : ℕ, x ∈ᴮ layer k) :
    Γ ≤ bSet.injects_into A bSet.omega := by
  classical
  choose F hF using fun k => exists_namedPackingCover (cap k) (hCap k)
  let f (n : ℕ) := let p := Nat.unpair n; if h : p.2 < cap p.1 then F p.1 ⟨p.2,h⟩ else ∅
  apply injects_into_omega_of_checked_cover f
  apply le_iInf
  intro x
  rw [← deduction]
  have hL : Γ ⊓ (x ∈ᴮ A) ≤ ⨆ k : ℕ, x ∈ᴮ layer k :=
    (le_inf (inf_le_left.trans (hCover.trans (iInf_le _ x))) inf_le_right).trans bv_imp_elim
  refine (le_inf le_rfl hL).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro k
  have hTerms : (Γ ⊓ (x ∈ᴮ A)) ⊓ (x ∈ᴮ layer k) ≤ ⨆ j : Fin (cap k), x =ᴮ F k j :=
    (le_inf (inf_le_left.trans (inf_le_left.trans ((hF k).trans (iInf_le _ x)))) inf_le_right).trans bv_imp_elim
  refine hTerms.trans (iSup_le fun j => ?_)
  apply le_iSup_of_le (Nat.pair k j.val)
  obtain ⟨j,hj⟩ := j
  unfold f
  rw [Nat.unpair_pair]
  simp [hj]

#print axioms injects_into_omega_of_checked_cover
#print axioms injects_into_omega_of_countable_finite_packing

end A4CH

