import A4CHBorelDerivationEvaluation
import A4CHBinaryRelationCodes

/-! Decode a binary real into a Borel derivation's nodes, child relation,
operation flags and generator references. A valid evaluator makes it a
single-valued code for a set of source points. -/

open Lattice
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Five fixed tags distinguish nodes, edges, leaves, negative nodes
and references to the generator sequence. -/
def codedDerivationBit (code : bSet B) (tag i j : ℕ) : B :=
  bSet.of_nat (Nat.pair tag (Nat.pair i j)) ∈ᴮ code

def codedDerivationUnary (code : bSet B) (tag : ℕ) : bSet B :=
  bSet.mk ℕ bSet.of_nat (fun i => codedDerivationBit code tag i 0)

def codedDerivationBinary (code : bSet B) (tag : ℕ) : bSet B :=
  bSet.mk (ℕ × ℕ) (fun p => bSet.pair (bSet.of_nat p.1) (bSet.of_nat p.2))
    (fun p => codedDerivationBit code tag p.1 p.2)

theorem codedDerivationUnary_mem (code : bSet B) (tag i : ℕ) :
    (bSet.of_nat i ∈ᴮ codedDerivationUnary code tag) = codedDerivationBit code tag i 0 := by
  rw [bSet.mem_unfold]
  change (⨆ j : ℕ, codedDerivationBit code tag j 0 ⊓ ((bSet.of_nat i : bSet B) =ᴮ bSet.of_nat j)) = _
  apply le_antisymm _ (le_iSup_of_le i (le_inf le_rfl bSet.bv_refl))
  apply iSup_le
  intro j
  by_cases h : i = j
  · subst j
    exact inf_le_left
  · exact inf_le_right.trans ((bSet.of_nat_inj' h).le.trans bot_le)

theorem codedDerivationBinary_mem (code : bSet B) (tag i j : ℕ) :
    (bSet.pair (bSet.of_nat i) (bSet.of_nat j) ∈ᴮ codedDerivationBinary code tag) =
      codedDerivationBit code tag i j := by
  rw [bSet.mem_unfold]
  change (⨆ p : ℕ × ℕ, codedDerivationBit code tag p.1 p.2 ⊓
    ((bSet.pair (bSet.of_nat i : bSet B) (bSet.of_nat j)) =ᴮ bSet.pair (bSet.of_nat p.1) (bSet.of_nat p.2))) = _
  apply le_antisymm _ (le_iSup_of_le (i,j) (le_inf le_rfl bSet.bv_refl))
  apply iSup_le
  rintro ⟨m,n⟩
  have hp := bSet.pair_eq_pair_iff.mp (show
    (bSet.pair (bSet.of_nat i : bSet B) (bSet.of_nat j) =ᴮ bSet.pair (bSet.of_nat m) (bSet.of_nat n)) ≤ _ from le_rfl)
  by_cases hi : i = m
  · subst m
    by_cases hj : j = n
    · subst n
      exact inf_le_left
    · exact inf_le_right.trans (hp.2.trans ((bSet.of_nat_inj' hj).le.trans bot_le))
  · exact inf_le_right.trans (hp.1.trans ((bSet.of_nat_inj' hi).le.trans bot_le))

abbrev codedNodes (code : bSet B) : bSet B := codedDerivationUnary code 0
abbrev codedEdges (code : bSet B) : bSet B := codedDerivationBinary code 1
abbrev codedLeaves (code : bSet B) : bSet B := codedDerivationUnary code 2
abbrev codedNegative (code : bSet B) : bSet B := codedDerivationUnary code 3
abbrev codedGeneratorReferences (code : bSet B) : bSet B := codedDerivationBinary code 4

/-- Leaf events are read from the actual named generator graph. An empty
reference list gives the empty event. -/
def codedDerivationLeafBits (X generators code : bSet B) : bSet B :=
  let domain := bSet.prod (codedNodes code) X
  bSet.subset.mk (u := domain) (fun p =>
    ⨆ i : bSet B, (bSet.pair ((codedNodes code).func p.1) i ∈ᴮ codedGeneratorReferences code) ⊓
      (⨆ A : bSet B, (bSet.pair i A ∈ᴮ generators) ⊓ (X.func p.2 ∈ᴮ A)))

def codedDerivationEvaluation (X generators code valuation : bSet B) : B :=
  derivationEvaluationValue X (codedNodes code) (codedEdges code) (codedLeaves code) (codedNegative code)
    (codedDerivationLeafBits X generators code) valuation

def codedDerivationShape (code : bSet B) : B :=
  ((code ∈ᴮ binaryReals) ⊓ wellFoundedDependencyValue (codedNodes code) (codedEdges code)) ⊓
    (bSet.of_nat 0 ∈ᴮ codedNodes code)

/-- The root set obtained from one real and the designated generator
sequence. Evaluation witnesses are projected out of the relation. -/
def codedDerivationValue (X generators code A : bSet B) : B :=
  codedDerivationShape code ⊓ ⨆ valuation : bSet B, codedDerivationEvaluation X generators code valuation ⊓
    (A =ᴮ namedDerivationResult X valuation (bSet.of_nat 0))

/-- A real code has at most one evaluated Borel result on every Boolean
condition, regardless of which valuation witnesses are available. -/
theorem codedDerivationValue_functional {Γ : B} {X generators code A C : bSet B}
    (ha : Γ ≤ codedDerivationValue X generators code A)
    (hc : Γ ≤ codedDerivationValue X generators code C) : Γ ≤ A =ᴮ C := by
  have hShape : Γ ≤ codedDerivationShape code := ha.trans inf_le_left
  have hWF := hShape.trans (inf_le_left.trans inf_le_right)
  have hRoot := hShape.trans inf_le_right
  refine (le_inf le_rfl (ha.trans (show codedDerivationValue X generators code A ≤
    ⨆ F : bSet B, codedDerivationEvaluation X generators code F ⊓
      (A =ᴮ namedDerivationResult X F (bSet.of_nat 0)) from inf_le_right))).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro F
  let Δ := Γ ⊓ (codedDerivationEvaluation X generators code F ⊓ (A =ᴮ namedDerivationResult X F (bSet.of_nat 0)))
  have hc' : Δ ≤ ⨆ G : bSet B, codedDerivationEvaluation X generators code G ⊓
      (C =ᴮ namedDerivationResult X G (bSet.of_nat 0)) := inf_le_left.trans (hc.trans inf_le_right)
  refine (le_inf le_rfl hc').trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro G
  let Ξ := Δ ⊓ (codedDerivationEvaluation X generators code G ⊓ (C =ᴮ namedDerivationResult X G (bSet.of_nat 0)))
  have hΓ : Ξ ≤ Γ := inf_le_left.trans inf_le_left
  have he : Ξ ≤ namedDerivationResult X F (bSet.of_nat 0) =ᴮ namedDerivationResult X G (bSet.of_nat 0) :=
    namedDerivationResult_unique (hΓ.trans hWF) (hΓ.trans hRoot)
      (inf_le_left.trans (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_left)
  exact bSet.bv_trans (inf_le_left.trans (inf_le_right.trans inf_le_right))
    (bSet.bv_trans he (bSet.bv_symm (inf_le_right.trans inf_le_right)))

#print axioms codedDerivationBinary_mem
#print axioms codedDerivationValue_functional

end A4CH
