import A4CHPreimageCode
import Mathlib.Data.Nat.Pairing

/-! Actual Boolean names interleaving the bits of a sequence of binary reals. -/

open Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def interleaveWeight (f : bSet B) (k : ℕ) : B :=
  namedOutputIn f (bSet.of_nat (Nat.unpair k).1) (namedCoordinate (bSet.of_nat (Nat.unpair k).2))

/-- The real at position `Nat.pair n j` records coordinate `j` of item
`n` in an actual named sequence. -/
def interleavedBinarySequence (f : bSet B) : bSet B :=
  bSet.mk ℕ bSet.of_nat (interleaveWeight f)

theorem interleavedBinarySequence_mem (f : bSet B) (n j : ℕ) :
    (bSet.of_nat (Nat.pair n j) ∈ᴮ interleavedBinarySequence f) =
      namedOutputIn f (bSet.of_nat n) (namedCoordinate (bSet.of_nat j)) := by
  let k := Nat.pair n j
  rw [bSet.mem_unfold]
  change (⨆ m : ℕ, interleaveWeight f m ⊓ ((bSet.of_nat k : bSet B) =ᴮ bSet.of_nat m)) = _
  have ha : interleaveWeight f k = namedOutputIn f (bSet.of_nat n) (namedCoordinate (bSet.of_nat j)) := by
    simp only [k,interleaveWeight,Nat.unpair_pair]
  rw [← ha]
  apply le_antisymm _ (le_iSup_of_le k (le_inf le_rfl bSet.bv_refl))
  apply iSup_le
  intro m
  by_cases h : k = m
  · subst m
    exact inf_le_left
  · exact inf_le_right.trans ((bSet.of_nat_inj' h).le.trans bot_le)

theorem interleavedBinarySequence_isReal (f : bSet B) :
    (⊤ : B) ≤ interleavedBinarySequence f ∈ᴮ binaryReals := by
  apply bSet.bv_powerset_spec.mp
  rw [bSet.subset_unfold']
  apply le_iInf
  intro z
  rw [← deduction,top_inf_eq,bSet.mem_unfold]
  apply iSup_le
  intro k
  exact bSet.mem_congr (bSet.bv_symm inf_le_right) bSet.bv_refl (le_top.trans bSet.of_nat_mem_omega)

private theorem namedNaturals_forall (P : bSet B → B) (hP : bSet.B_ext P) :
    (⨅ n : bSet B, (n ∈ᴮ bSet.omega) ⟹ P n) = ⨅ n : ℕ, P (bSet.of_nat n) := by
  refine (bSet.bounded_forall (v := (bSet.omega : bSet B)) (ϕ := P) (h_congr := hP)).symm.trans ?_
  simp only [bSet.omega_bval,bSet.omega_func,top_imp]
  exact le_antisymm (le_iInf fun n => iInf_le _ (ULift.up n)) (le_iInf fun n => iInf_le _ n.down)

private theorem biimp_ext {P Q : bSet B → B} (hP : bSet.B_ext P) (hQ : bSet.B_ext Q) :
    bSet.B_ext (fun z => biimp (P z) (Q z)) :=
  bSet.B_ext_inf (bSet.B_ext_imp (h₁ := hP) (h₂ := hQ)) (bSet.B_ext_imp (h₁ := hQ) (h₂ := hP))

private theorem outputIn_ext_point (f U : bSet B) : bSet.B_ext (fun x => namedOutputIn f x U) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_left)

private theorem outputIn_ext_bit (f x : bSet B) : bSet.B_ext (fun j => namedOutputIn f x (namedCoordinate j)) := by
  simp only [namedOutputIn,namedCoordinate_mem]
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_left)
    bSet.B_ext_const)

/-- The actual bit-interleaving code is injective on named sequences of
binary reals, on any Boolean condition where they are functions. -/
theorem interleavedBinarySequence_injective {Γ : B} {f g : bSet B}
    (hf : Γ ≤ bSet.is_function bSet.omega binaryReals f)
    (hg : Γ ≤ bSet.is_function bSet.omega binaryReals g)
    (he : Γ ≤ interleavedBinarySequence f =ᴮ interleavedBinarySequence g) : Γ ≤ f =ᴮ g := by
  apply concept_eq_of_coordinatePreimages hf hg
  unfold agreesOnCoordinatePreimages
  rw [namedNaturals_forall _ (bSet.B_ext_iInf (h := fun j => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
    (h₂ := biimp_ext (outputIn_ext_point f (namedCoordinate j)) (outputIn_ext_point g (namedCoordinate j)))))]
  apply le_iInf
  intro n
  rw [namedNaturals_forall _ (biimp_ext (outputIn_ext_bit f _) (outputIn_ext_bit g _))]
  apply le_iInf
  intro j
  rw [← interleavedBinarySequence_mem f n j,← interleavedBinarySequence_mem g n j]
  apply le_inf
  · rw [← deduction]
    exact bSet.mem_congr bSet.bv_refl (inf_le_left.trans he) inf_le_right
  · rw [← deduction]
    exact bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans he)) inf_le_right

private theorem interleaveWeight_ext (k : ℕ) : bSet.B_ext (fun f : bSet B => interleaveWeight f k) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_right)

theorem interleavedBinarySequence_congr {Γ : B} {f g : bSet B} (h : Γ ≤ f =ᴮ g) :
    Γ ≤ interleavedBinarySequence f =ᴮ interleavedBinarySequence g := by
  have step {f g : bSet B} (h : Γ ≤ f =ᴮ g) :
      Γ ≤ interleavedBinarySequence f ⊆ᴮ interleavedBinarySequence g := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,bSet.mem_unfold,inf_iSup_eq']
    apply iSup_le
    intro k
    let Δ := Γ ⊓ (interleaveWeight f k ⊓ (z =ᴮ bSet.of_nat k))
    have hw : Δ ≤ interleaveWeight g k :=
      (le_inf (inf_le_left.trans h) (inf_le_right.trans inf_le_left)).trans ((interleaveWeight_ext k) f g)
    rw [bSet.mem_unfold]
    exact le_iSup_of_le k (le_inf hw (inf_le_right.trans inf_le_right))
  exact bSet.subset_ext (step h) (step (bSet.bv_symm h))

/-- Actual bit interleaving witnesses the internal injection from
sequences of binary reals into the binary reals. -/
theorem binaryRealSequences_injects_reals :
    (⊤ : B) ≤ bSet.injects_into (bSet.functions bSet.omega binaryReals) binaryReals := by
  apply injectionFromNamedValues interleavedBinarySequence
    (fun _ _ => interleavedBinarySequence_congr le_rfl)
    (fun a => le_top.trans (interleavedBinarySequence_isReal a))
  intro Δ f g _ hf hg he
  exact interleavedBinarySequence_injective (bSet.mem_functions_iff.mp hf) (bSet.mem_functions_iff.mp hg) he

#print axioms interleavedBinarySequence_mem
#print axioms interleavedBinarySequence_injective
#print axioms binaryRealSequences_injects_reals

end A4CH
