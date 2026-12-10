import A4CHBinaryInterleaving

/-! Code arbitrary internal countable relations by binary reals. A single
relation can hold tagged edges, operation flags and generator indices. -/

open Lattice
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def relationBit (rel : bSet B) (k : ℕ) : B :=
  bSet.pair (bSet.of_nat (Nat.unpair k).1) (bSet.of_nat (Nat.unpair k).2) ∈ᴮ rel

/-- The real whose `Nat.pair i j` bit records the named ordered pair
`(i,j)` in the relation. -/
def namedBinaryRelationCode (rel : bSet B) : bSet B :=
  bSet.mk ℕ bSet.of_nat (relationBit rel)

theorem namedBinaryRelationCode_mem (rel : bSet B) (i j : ℕ) :
    (bSet.of_nat (Nat.pair i j) ∈ᴮ namedBinaryRelationCode rel) =
      (bSet.pair (bSet.of_nat i) (bSet.of_nat j) ∈ᴮ rel) := by
  let k := Nat.pair i j
  rw [bSet.mem_unfold]
  change (⨆ m : ℕ, relationBit rel m ⊓ ((bSet.of_nat k : bSet B) =ᴮ bSet.of_nat m)) = _
  have he : relationBit rel k = (bSet.pair (bSet.of_nat i) (bSet.of_nat j) ∈ᴮ rel) := by
    simp only [relationBit,k,Nat.unpair_pair]
  rw [← he]
  apply le_antisymm _ (le_iSup_of_le k (le_inf le_rfl bSet.bv_refl))
  apply iSup_le
  intro m
  by_cases h : k = m
  · subst m
    exact inf_le_left
  · exact inf_le_right.trans ((bSet.of_nat_inj' h).le.trans bot_le)

theorem namedBinaryRelationCode_isReal (rel : bSet B) :
    (⊤ : B) ≤ namedBinaryRelationCode rel ∈ᴮ binaryReals := by
  apply bSet.bv_powerset_spec.mp
  rw [bSet.subset_unfold']
  apply le_iInf
  intro z
  rw [← deduction,top_inf_eq,bSet.mem_unfold]
  apply iSup_le
  intro k
  exact bSet.mem_congr (bSet.bv_symm inf_le_right) bSet.bv_refl (le_top.trans bSet.of_nat_mem_omega)

private theorem namedBinaryRelationCode_mono_context {Γ : B} {r s : bSet B}
    (h : Γ ≤ r =ᴮ s) : Γ ≤ namedBinaryRelationCode r ⊆ᴮ namedBinaryRelationCode s := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro z
  rw [← deduction,bSet.mem_unfold,inf_iSup_eq']
  apply iSup_le
  intro k
  let Δ := Γ ⊓ (relationBit r k ⊓ (z =ᴮ bSet.of_nat k))
  have hb : Δ ≤ relationBit s k :=
    bSet.mem_congr bSet.bv_refl (inf_le_left.trans h) (inf_le_right.trans inf_le_left)
  rw [bSet.mem_unfold]
  exact le_iSup_of_le k (le_inf hb (inf_le_right.trans inf_le_right))

private theorem namedBinaryRelationCode_congr {Γ : B} {r s : bSet B} (h : Γ ≤ r =ᴮ s) :
    Γ ≤ namedBinaryRelationCode r =ᴮ namedBinaryRelationCode s :=
  bSet.subset_ext (namedBinaryRelationCode_mono_context h)
    (namedBinaryRelationCode_mono_context (bSet.bv_symm h))

private theorem boundedNaturalAll (P : bSet B → B) (hP : bSet.B_ext P) :
    (⨅ n : bSet B, (n ∈ᴮ bSet.omega) ⟹ P n) = ⨅ n : ℕ, P (bSet.of_nat n) := by
  refine (bSet.bounded_forall (v := (bSet.omega : bSet B)) (ϕ := P) (h_congr := hP)).symm.trans ?_
  simp only [bSet.omega_bval,bSet.omega_func,top_imp]
  exact le_antisymm (le_iInf fun n => iInf_le _ (ULift.up n)) (le_iInf fun n => iInf_le _ n.down)

private theorem biimp_ext {P Q : bSet B → B} (hP : bSet.B_ext P) (hQ : bSet.B_ext Q) :
    bSet.B_ext (fun z => biimp (P z) (Q z)) :=
  bSet.B_ext_inf (bSet.B_ext_imp (h₁ := hP) (h₂ := hQ)) (bSet.B_ext_imp (h₁ := hQ) (h₂ := hP))

private theorem relationSubset_of_pairAgreement {Γ : B} {r s : bSet B}
    (hR : Γ ≤ r ⊆ᴮ bSet.prod bSet.omega bSet.omega)
    (h : Γ ≤ ⨅ x : bSet B, (x ∈ᴮ bSet.omega) ⟹ ⨅ y : bSet B, (y ∈ᴮ bSet.omega) ⟹
      ((bSet.pair x y ∈ᴮ r) ⟹ (bSet.pair x y ∈ᴮ s))) : Γ ≤ r ⊆ᴮ s := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro p
  rw [← deduction]
  let Δ := Γ ⊓ (p ∈ᴮ r)
  have hΓ : Δ ≤ Γ := inf_le_left
  obtain ⟨x,hx,y,hy,hp⟩ := bSet.mem_prod_iff₂.mp
    (bSet.mem_of_mem_subset (hΓ.trans hR) (show Δ ≤ p ∈ᴮ r from inf_le_right))
  have hPair : Δ ≤ bSet.pair x y ∈ᴮ r := bSet.mem_congr hp bSet.bv_refl inf_le_right
  have hRow : Δ ≤ ⨅ y : bSet B, (y ∈ᴮ bSet.omega) ⟹ ((bSet.pair x y ∈ᴮ r) ⟹ (bSet.pair x y ∈ᴮ s)) :=
    (le_inf (hΓ.trans (h.trans (iInf_le _ x))) hx).trans bv_imp_elim
  have hyAt : Δ ≤ (bSet.pair x y ∈ᴮ r) ⟹ (bSet.pair x y ∈ᴮ s) :=
    (le_inf (hRow.trans (iInf_le _ y)) hy).trans bv_imp_elim
  exact bSet.mem_congr (bSet.bv_symm hp) bSet.bv_refl ((le_inf hyAt hPair).trans bv_imp_elim)

private theorem pairAgreement_of_binaryRelationCode_eq {Γ : B} {r s : bSet B}
    (h : Γ ≤ namedBinaryRelationCode r =ᴮ namedBinaryRelationCode s) :
    Γ ≤ ⨅ x : bSet B, (x ∈ᴮ bSet.omega) ⟹ ⨅ y : bSet B, (y ∈ᴮ bSet.omega) ⟹
      biimp (bSet.pair x y ∈ᴮ r) (bSet.pair x y ∈ᴮ s) := by
  rw [boundedNaturalAll _ (bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
    (h₂ := biimp_ext bSet.B_ext_pair_mem_left bSet.B_ext_pair_mem_left)))]
  apply le_iInf
  intro x
  rw [boundedNaturalAll _ (biimp_ext bSet.B_ext_pair_mem_right bSet.B_ext_pair_mem_right)]
  apply le_iInf
  intro y
  rw [← namedBinaryRelationCode_mem r x y,← namedBinaryRelationCode_mem s x y]
  apply le_inf
  · rw [← deduction]
    exact bSet.mem_congr bSet.bv_refl (inf_le_left.trans h) inf_le_right
  · rw [← deduction]
    exact bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans h)) inf_le_right

/-- Equality of the codes determines arbitrary named relations on the
natural numbers, including their non-ground members. -/
theorem namedBinaryRelationCode_injective {Γ : B} {r s : bSet B}
    (hr : Γ ≤ r ⊆ᴮ bSet.prod bSet.omega bSet.omega)
    (hs : Γ ≤ s ⊆ᴮ bSet.prod bSet.omega bSet.omega)
    (h : Γ ≤ namedBinaryRelationCode r =ᴮ namedBinaryRelationCode s) : Γ ≤ r =ᴮ s := by
  have step {r s : bSet B} (hr : Γ ≤ r ⊆ᴮ bSet.prod bSet.omega bSet.omega)
      (h : Γ ≤ namedBinaryRelationCode r =ᴮ namedBinaryRelationCode s) : Γ ≤ r ⊆ᴮ s := by
    apply relationSubset_of_pairAgreement hr
    have hAll := pairAgreement_of_binaryRelationCode_eq h
    apply le_iInf
    intro x
    rw [← deduction]
    have hx : Γ ⊓ (x ∈ᴮ bSet.omega) ≤ ⨅ y : bSet B, (y ∈ᴮ bSet.omega) ⟹
        biimp (bSet.pair x y ∈ᴮ r) (bSet.pair x y ∈ᴮ s) :=
      (le_inf (inf_le_left.trans (hAll.trans (iInf_le _ x))) inf_le_right).trans bv_imp_elim
    apply le_iInf
    intro y
    rw [← deduction]
    exact ((le_inf (inf_le_left.trans (hx.trans (iInf_le _ y))) inf_le_right).trans bv_imp_elim).trans biimp_mp
  exact bSet.subset_ext (step hr h) (step hs (bSet.bv_symm h))

/-- The actual coding graph witnesses that all internal countable binary
relations inject into the binary reals. -/
theorem binaryRelations_injects_reals :
    (⊤ : B) ≤ bSet.injects_into (bSet.bv_powerset (bSet.prod bSet.omega bSet.omega)) binaryReals := by
  apply injectionFromNamedValues namedBinaryRelationCode
    (fun _ _ => namedBinaryRelationCode_congr le_rfl)
    (fun a => le_top.trans (namedBinaryRelationCode_isReal a))
  intro Δ r s _ hr hs he
  exact namedBinaryRelationCode_injective (bSet.bv_powerset_spec.mpr hr) (bSet.bv_powerset_spec.mpr hs) he

#print axioms namedBinaryRelationCode_mem
#print axioms namedBinaryRelationCode_injective
#print axioms binaryRelations_injects_reals

end A4CH
