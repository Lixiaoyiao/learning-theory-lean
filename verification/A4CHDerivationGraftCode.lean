import A4CHDerivationIndexed

/-! A new root and disjoint copies of all the source codes have a concrete
binary-real representation. The source codes may themselves be mixed names. -/

open Lattice
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def graftedNode (branch i : ℕ) : ℕ := Nat.pair branch i + 1

private theorem graft_decompose (i : ℕ) :
    i = 0 ∨ ∃ k j : ℕ, i = graftedNode k j := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i =>
    exact Or.inr ⟨(Nat.unpair i).1,(Nat.unpair i).2,congrArg Nat.succ (Nat.pair_unpair i).symm⟩

theorem iSup_graftedNodes (V : ℕ → B) :
    (⨆ i, V i) = V 0 ⊔ ⨆ k : ℕ, ⨆ j : ℕ, V (graftedNode k j) := by
  apply le_antisymm
  · apply iSup_le
    intro i
    obtain rfl | ⟨k,j,rfl⟩ := graft_decompose i
    · exact le_sup_left
    · exact (le_iSup_of_le k (le_iSup (fun j : ℕ => V (graftedNode k j)) j)).trans le_sup_right
  · exact sup_le (le_iSup _ 0) (iSup_le fun _ => iSup_le fun _ => le_iSup _ _)

theorem iInf_graftedNodes (V : ℕ → B) :
    (⨅ i, V i) = V 0 ⊓ ⨅ k : ℕ, ⨅ j : ℕ, V (graftedNode k j) := by
  apply le_antisymm
  · exact le_inf (iInf_le _ 0) (le_iInf fun _ => le_iInf fun _ => iInf_le _ _)
  · apply le_iInf
    intro i
    obtain rfl | ⟨k,j,rfl⟩ := graft_decompose i
    · exact inf_le_left
    · exact inf_le_right.trans ((iInf_le _ k).trans (iInf_le _ j))

private def graftedRootBit (neg : Bool) (tag : ℕ) : B :=
  if tag = 0 ∨ (tag = 3 ∧ neg = true) then ⊤ else ⊥

private def graftedBit (codes : ℕ → bSet B) (neg : Bool) (tag i j : ℕ) : B :=
  match i with
  | 0 => graftedRootBit neg tag
  | i+1 =>
    let p := Nat.unpair i
    if tag = 1 then
      match j with
      | 0 => if p.2 = 0 then ⊤ else ⊥
      | j+1 =>
        let q := Nat.unpair j
        if p.1 = q.1 then codedDerivationBit (codes p.1) tag p.2 q.2 else ⊥
    else codedDerivationBit (codes p.1) tag p.2 j

/-- Encode a disjoint countable forest with a new union or complement node. -/
def graftedDerivationCode (codes : ℕ → bSet B) (neg : Bool) : bSet B :=
  weightedNatName (fun n =>
    let p := Nat.unpair n
    let q := Nat.unpair p.2
    graftedBit codes neg p.1 q.1 q.2)

private theorem graftedCode_bit (codes : ℕ → bSet B) (neg : Bool) (tag i j : ℕ) :
    codedDerivationBit (graftedDerivationCode codes neg) tag i j = graftedBit codes neg tag i j := by
  unfold codedDerivationBit graftedDerivationCode
  simp only [weightedNatName_mem,Nat.unpair_pair]

theorem graftedDerivationCode_real (codes : ℕ → bSet B) (neg : Bool) :
    (⊤ : B) ≤ graftedDerivationCode codes neg ∈ᴮ binaryReals := by
  apply bSet.bv_powerset_spec.mp
  exact weightedNatName_subset_omega _

theorem graftedCode_root_node (codes : ℕ → bSet B) (neg : Bool) :
    codedDerivationBit (graftedDerivationCode codes neg) 0 0 0 = ⊤ := by
  rw [graftedCode_bit]
  simp [graftedBit,graftedRootBit]

theorem graftedCode_root_noParent (codes : ℕ → bSet B) (neg : Bool) (i : ℕ) :
    codedDerivationBit (graftedDerivationCode codes neg) 1 0 i = ⊥ := by
  rw [graftedCode_bit]
  simp [graftedBit,graftedRootBit]

theorem graftedCode_root_leaf (codes : ℕ → bSet B) (neg : Bool) :
    codedDerivationBit (graftedDerivationCode codes neg) 2 0 0 = ⊥ := by
  rw [graftedCode_bit]
  simp [graftedBit,graftedRootBit]

theorem graftedCode_root_neg (codes : ℕ → bSet B) (neg : Bool) :
    codedDerivationBit (graftedDerivationCode codes neg) 3 0 0 = if neg then ⊤ else ⊥ := by
  rw [graftedCode_bit]
  simp [graftedBit,graftedRootBit]

theorem graftedCode_components_nonedge (codes : ℕ → bSet B) (neg : Bool)
    (tag k i j : ℕ) (ht : tag ≠ 1) :
    codedDerivationBit (graftedDerivationCode codes neg) tag (graftedNode k i) j =
      codedDerivationBit (codes k) tag i j := by
  rw [graftedCode_bit]
  simp [graftedBit,graftedNode,ht]

theorem graftedCode_components_edge (codes : ℕ → bSet B) (neg : Bool) (k l i j : ℕ) :
    codedDerivationBit (graftedDerivationCode codes neg) 1 (graftedNode k i) (graftedNode l j) =
      if k = l then codedDerivationBit (codes k) 1 i j else ⊥ := by
  rw [graftedCode_bit]
  simp [graftedBit,graftedNode]

theorem graftedCode_components_root (codes : ℕ → bSet B) (neg : Bool) (k i : ℕ) :
    codedDerivationBit (graftedDerivationCode codes neg) 1 (graftedNode k i) 0 =
      if i = 0 then ⊤ else ⊥ := by
  rw [graftedCode_bit]
  simp [graftedBit,graftedNode]

/-- The copied valuation uses the original rows in its disjoint branches. -/
def graftedValuationRow (F : ℕ → bSet B) (neg : Bool) (i : ℕ) (x : bSet B) : B :=
  match i with
  | 0 => if neg then (⨆ k : ℕ, derivationBit (F k) (bSet.of_nat 0) x)ᶜ
               else ⨆ k : ℕ, derivationBit (F k) (bSet.of_nat 0) x
  | i+1 => let p := Nat.unpair i; derivationBit (F p.1) (bSet.of_nat p.2) x

private theorem graftedValuationRow_ext (F : ℕ → bSet B) (neg : Bool) (i : ℕ) :
    bSet.B_ext (graftedValuationRow F neg i) := by
  have h : bSet.B_ext (fun x => ⨆ k : ℕ, derivationBit (F k) (bSet.of_nat 0) x) :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_pair_mem_right)
  cases i with
  | zero =>
    cases neg
    · exact h
    · exact bSet.B_ext_neg (h := h)
  | succ i => exact bSet.B_ext_pair_mem_right

def graftedDerivationValuation (X : bSet B) (F : ℕ → bSet B) (neg : Bool) : bSet B :=
  namedNatRows X (fun _ => ⊤) (graftedValuationRow F neg)

theorem graftedValuation_bit (X : bSet B) (F : ℕ → bSet B) (neg : Bool) (i : ℕ) (x : bSet B) :
    derivationBit (graftedDerivationValuation X F neg) (bSet.of_nat i) x =
      (x ∈ᴮ X) ⊓ graftedValuationRow F neg i x := by
  unfold derivationBit graftedDerivationValuation
  rw [namedNatRows_mem _ _ _ (graftedValuationRow_ext F neg),top_inf_eq]

theorem graftedValuation_component (F : ℕ → bSet B) (neg : Bool) (k i : ℕ) (x : bSet B) :
    graftedValuationRow F neg (graftedNode k i) x = derivationBit (F k) (bSet.of_nat i) x := by
  simp [graftedValuationRow,graftedNode]

#print axioms graftedCode_components_edge
#print axioms graftedValuation_bit

end A4CH


