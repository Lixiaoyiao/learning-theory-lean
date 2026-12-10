import A4CHCollapseInputEmbedding
import A4CHNamedBinarySubspaceBorel

/-! Internal coding of a countably separated measurable space by
membership bits, including the actual injection graph. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedMembershipCode (E : ℕ → bSet B) (x : bSet B) : bSet B :=
  bSet.mk ℕ bSet.of_nat (fun n => x ∈ᴮ E n)

theorem namedMembershipCode_mem_iff (E : ℕ → bSet B) (x a : bSet B) :
    (a ∈ᴮ namedMembershipCode E x) = ⨆ n : ℕ, (x ∈ᴮ E n) ⊓ (a =ᴮ bSet.of_nat n) :=
  bSet.mem_unfold

theorem namedMembershipCode_bit (E : ℕ → bSet B) (x : bSet B) (j : ℕ) :
    (bSet.of_nat j ∈ᴮ namedMembershipCode E x) = (x ∈ᴮ E j) := by
  rw [namedMembershipCode_mem_iff]
  apply le_antisymm
  · apply iSup_le
    intro n
    by_cases h : j = n
    · subst n
      exact inf_le_left
    · rw [bSet.of_nat_inj' h,inf_bot_eq]
      exact bot_le
  · exact le_iSup_of_le j (le_inf le_rfl bSet.bv_refl)

theorem namedMembershipCode_real (E : ℕ → bSet B) (x : bSet B) :
    (⊤ : B) ≤ namedMembershipCode E x ∈ᴮ binaryReals := by
  apply bSet.bv_powerset_spec.mp
  apply namedEvent_subset_of_mem
  intro a
  rw [namedMembershipCode_mem_iff,top_inf_eq]
  exact iSup_le (fun n => bSet.mem_congr (bSet.bv_symm inf_le_right) bSet.bv_refl
    (le_top.trans (bSet.of_nat_mem_omega (n := n))))

theorem namedMembershipCode_congr (E : ℕ → bSet B) (x y : bSet B) :
    (x =ᴮ y) ≤ namedMembershipCode E x =ᴮ namedMembershipCode E y := by
  have sub (a b : bSet B) : (a =ᴮ b) ≤ namedMembershipCode E a ⊆ᴮ namedMembershipCode E b := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedMembershipCode_mem_iff,namedMembershipCode_mem_iff,inf_iSup_eq']
    apply iSup_le
    intro n
    exact le_iSup_of_le n (le_inf (bSet.mem_congr inf_le_left bSet.bv_refl
      (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_right))
  exact bSet.subset_ext (sub x y) (bSet.bv_symm le_rfl |>.trans (sub y x))

def namedMembershipCodingGraph (X : bSet B) (E : ℕ → bSet B) : bSet B :=
  namedPairRelation X binaryReals (fun x a => namedMembershipCode E x =ᴮ a)

theorem namedMembershipCodingGraph_pair (X : bSet B) (E : ℕ → bSet B) (x a : bSet B) :
    (bSet.pair x a ∈ᴮ namedMembershipCodingGraph X E) =
      ((x ∈ᴮ X) ⊓ (a ∈ᴮ binaryReals)) ⊓ (namedMembershipCode E x =ᴮ a) :=
  namedPairRelation_mem X binaryReals (fun x a => namedMembershipCode E x =ᴮ a)
    (fun _ x y => bSet.bv_trans (bSet.bv_symm (inf_le_left.trans (namedMembershipCode_congr E x y))) inf_le_right)
    (fun _ => bSet.B_ext_bv_eq_right) x a

theorem namedMembershipCodingGraph_function (X : bSet B) (E : ℕ → bSet B) :
    (⊤ : B) ≤ bSet.is_function X binaryReals (namedMembershipCodingGraph X E) := by
  refine le_inf (le_inf ?_ ?_) bSet.subset.mk_subset
  · apply le_iInf
    intro x
    apply le_iInf
    intro y
    apply le_iInf
    intro a
    apply le_iInf
    intro b
    rw [← deduction,← deduction,top_inf_eq,namedMembershipCodingGraph_pair,namedMembershipCodingGraph_pair]
    exact bSet.bv_trans (bSet.bv_trans
      (bSet.bv_symm (inf_le_left.trans (inf_le_left.trans inf_le_right)))
      (inf_le_right.trans (namedMembershipCode_congr E x y)))
      (inf_le_left.trans (inf_le_right.trans inf_le_right))
  · apply le_iInf
    intro x
    rw [← deduction,top_inf_eq]
    apply le_iSup_of_le (namedMembershipCode E x)
    rw [namedMembershipCodingGraph_pair]
    exact le_inf (le_top.trans (namedMembershipCode_real E x))
      (le_inf (le_inf le_rfl (le_top.trans (namedMembershipCode_real E x))) bSet.bv_refl)

theorem namedMembershipCode_bit_injective {G : B} {X : bSet B} (E : ℕ → bSet B)
    (hSep : ∀ x y : bSet B, ((G ⊓ (x ∈ᴮ X)) ⊓ (y ∈ᴮ X)) ⊓
      (⨅ i : ℕ, biimp (x ∈ᴮ E i) (y ∈ᴮ E i)) ≤ x =ᴮ y)
    (x y : bSet B) :
    ((G ⊓ (x ∈ᴮ X)) ⊓ (y ∈ᴮ X)) ⊓ (namedMembershipCode E x =ᴮ namedMembershipCode E y) ≤ x =ᴮ y := by
  refine (le_inf inf_le_left (le_iInf fun n => ?_)).trans (hSep x y)
  rw [← namedMembershipCode_bit E x n,← namedMembershipCode_bit E y n]
  exact le_inf (deduction.mp (bSet.mem_congr bSet.bv_refl (inf_le_left.trans inf_le_right) inf_le_right))
    (deduction.mp (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans inf_le_right)) inf_le_right))

theorem namedMembershipCodingGraph_inj {G : B} {X : bSet B} (E : ℕ → bSet B)
    (hSep : ∀ x y : bSet B, ((G ⊓ (x ∈ᴮ X)) ⊓ (y ∈ᴮ X)) ⊓
      (⨅ i : ℕ, biimp (x ∈ᴮ E i) (y ∈ᴮ E i)) ≤ x =ᴮ y) :
    G ≤ bSet.is_inj (namedMembershipCodingGraph X E) := by
  apply le_iInf
  intro x
  apply le_iInf
  intro y
  apply le_iInf
  intro a
  apply le_iInf
  intro b
  rw [← deduction,namedMembershipCodingGraph_pair,namedMembershipCodingGraph_pair]
  refine (le_inf (le_inf (le_inf inf_le_left ?_) ?_) ?_).trans (namedMembershipCode_bit_injective E hSep x y)
  · exact inf_le_right.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  · exact inf_le_right.trans (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_left)))
  · exact bSet.bv_trans (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
      (bSet.bv_trans (inf_le_right.trans inf_le_right)
        (bSet.bv_symm (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans inf_le_right)))))

theorem namedCountableSeparation_real_coded {G : B} {X : bSet B} (E : ℕ → bSet B)
    (hSep : ∀ x y : bSet B, ((G ⊓ (x ∈ᴮ X)) ⊓ (y ∈ᴮ X)) ⊓
      (⨅ i : ℕ, biimp (x ∈ᴮ E i) (y ∈ᴮ E i)) ≤ x =ᴮ y) :
    G ≤ bSet.injects_into X binaryReals :=
  le_iSup_of_le (namedMembershipCodingGraph X E)
    (le_inf (le_top.trans ((namedMembershipCodingGraph_function X E).trans inf_le_left))
      (namedMembershipCodingGraph_inj E hSep))

#print axioms namedCountableSeparation_real_coded
end A4CH
