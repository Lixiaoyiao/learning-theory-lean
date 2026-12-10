import A4CHBorelRealDecoder

/-! Nat-indexed Boolean rows give actual internal valuation names and
reduce the decoded dependency operations to checked indices. -/

open Lattice
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def weightedNatName (w : ℕ → B) : bSet B := bSet.mk ℕ bSet.of_nat w

theorem weightedNatName_mem (w : ℕ → B) (n : ℕ) :
    ((bSet.of_nat n : bSet B) ∈ᴮ weightedNatName w) = w n := by
  rw [bSet.mem_unfold]
  change (⨆ k : ℕ, w k ⊓ ((bSet.of_nat n : bSet B) =ᴮ bSet.of_nat k)) = _
  apply le_antisymm _ (le_iSup_of_le n (le_inf le_rfl bSet.bv_refl))
  apply iSup_le
  intro k
  by_cases h : n = k
  · subst k
    exact inf_le_left
  · exact inf_le_right.trans ((bSet.of_nat_inj' h).le.trans bot_le)

theorem weightedNatName_subset_omega (w : ℕ → B) :
    (⊤ : B) ≤ weightedNatName w ⊆ᴮ bSet.omega := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro a
  rw [← deduction,top_inf_eq,bSet.mem_unfold]
  apply iSup_le
  intro k
  have he : w k ⊓ (a =ᴮ bSet.of_nat k) ≤ (bSet.of_nat k : bSet B) =ᴮ a :=
    bSet.bv_symm inf_le_right
  exact bSet.mem_congr he bSet.bv_refl (le_top.trans bSet.of_nat_mem_omega)

theorem weightedNatName_forall (w : ℕ → B) (P : bSet B → B) (hP : bSet.B_ext P) :
    (⨅ n : bSet B, (n ∈ᴮ weightedNatName w) ⟹ P n) =
      ⨅ n : ℕ, w n ⟹ P (bSet.of_nat n) :=
  (bSet.bounded_forall (v := weightedNatName w) (ϕ := P) (h_congr := hP)).symm

theorem weightedNatName_exists (w : ℕ → B) (P : bSet B → B) (hP : bSet.B_ext P) :
    (⨆ n : bSet B, (n ∈ᴮ weightedNatName w) ⊓ P n) =
      ⨆ n : ℕ, w n ⊓ P (bSet.of_nat n) :=
  (bSet.bounded_exists (v := weightedNatName w) (ϕ := P) (h_congr := hP)).symm

theorem omega_indexed_exists (P : bSet B → B) (hP : bSet.B_ext P) :
    (⨆ n : bSet B, (n ∈ᴮ bSet.omega) ⊓ P n) = ⨆ n : ℕ, P (bSet.of_nat n) := by
  refine (bSet.bounded_exists (v := (bSet.omega : bSet B)) (ϕ := P) (h_congr := hP)).symm.trans ?_
  simp only [bSet.omega_bval,bSet.omega_func,top_inf_eq]
  exact le_antisymm (iSup_le fun n => le_iSup (fun k : ℕ => P (bSet.of_nat k)) n.down)
    (iSup_le fun n => le_iSup (fun k : (bSet.omega : bSet B).type => P (bSet.of_nat k.down)) (ULift.up n))

theorem omega_indexed_forall (P : bSet B → B) (hP : bSet.B_ext P) :
    (⨅ n : bSet B, (n ∈ᴮ bSet.omega) ⟹ P n) = ⨅ n : ℕ, P (bSet.of_nat n) := by
  refine (bSet.bounded_forall (v := (bSet.omega : bSet B)) (ϕ := P) (h_congr := hP)).symm.trans ?_
  simp only [bSet.omega_bval,bSet.omega_func,top_imp]
  exact le_antisymm (le_iInf fun n => iInf_le _ (ULift.up n)) (le_iInf fun n => iInf_le _ n.down)

/-- The actual relation with a Nat-indexed weight and an extensional
pointwise truth value for each row. -/
def namedNatRows (X : bSet B) (w : ℕ → B) (V : ℕ → bSet B → B) : bSet B :=
  bSet.subset.mk (u := bSet.prod (weightedNatName w) X) (fun z => V z.1 (X.func z.2))

theorem namedNatRows_mem (X : bSet B) (w : ℕ → B) (V : ℕ → bSet B → B)
    (hV : ∀ i, bSet.B_ext (V i)) (i : ℕ) (x : bSet B) :
    (bSet.pair (bSet.of_nat i) x ∈ᴮ namedNatRows X w V) =
      (w i ⊓ (x ∈ᴮ X)) ⊓ V i x := by
  let U := bSet.prod (weightedNatName w) X
  let χ (p : U.type) := V p.1 (X.func p.2)
  change (bSet.pair (bSet.of_nat i) x ∈ᴮ bSet.subset.mk (u := U) χ) = _
  apply le_antisymm
  · refine (bSet.mem_subset.mk_iff.mp le_rfl).trans ?_
    apply iSup_le
    rintro ⟨j,k⟩
    change ((bSet.pair (bSet.of_nat i) x =ᴮ bSet.pair (bSet.of_nat j) (X.func k)) ⊓
      (V j (X.func k) ⊓ (w j ⊓ X.bval k))) ≤ _
    have he := bSet.pair_eq_pair_iff.mp (show
      (bSet.pair (bSet.of_nat i : bSet B) x =ᴮ bSet.pair (bSet.of_nat j) (X.func k)) ≤ _ from le_rfl)
    by_cases h : i = j
    · subst j
      let Δ := (bSet.pair (bSet.of_nat i) x =ᴮ bSet.pair (bSet.of_nat i) (X.func k)) ⊓
        (V i (X.func k) ⊓ (w i ⊓ X.bval k))
      have hX : Δ ≤ X.func k ∈ᴮ X :=
        (inf_le_right.trans (inf_le_right.trans inf_le_right)).trans (bSet.mem_mk' X k)
      have hx : Δ ≤ X.func k =ᴮ x := bSet.bv_symm (inf_le_left.trans he.2)
      exact le_inf (le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left))
        (bSet.mem_congr hx bSet.bv_refl hX)) ((le_inf hx (inf_le_right.trans inf_le_left)).trans (hV i _ _))
    · exact (inf_le_left.trans (he.1.trans ((bSet.of_nat_inj' h).le.trans bot_le)))
  · have hX : (w i ⊓ (x ∈ᴮ X)) ⊓ V i x ≤ ⨆ j, X.bval j ⊓ (x =ᴮ X.func j) := by
      rw [← bSet.mem_unfold]
      exact inf_le_left.trans inf_le_right
    refine (le_inf le_rfl hX).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro j
    let p : U.type := (i,j)
    apply bSet.mem_subset.mk_iff.mpr
    apply le_iSup_of_le p
    change _ ≤ (bSet.pair (bSet.of_nat i) x =ᴮ bSet.pair (bSet.of_nat i) (X.func j)) ⊓
      (V i (X.func j) ⊓ (w i ⊓ X.bval j))
    have he : ((w i ⊓ (x ∈ᴮ X)) ⊓ V i x) ⊓ (X.bval j ⊓ (x =ᴮ X.func j)) ≤ x =ᴮ X.func j :=
      inf_le_right.trans inf_le_right
    exact le_inf (bSet.pair_congr bSet.bv_refl he)
      (le_inf ((le_inf he (inf_le_left.trans inf_le_right)).trans (hV i _ _))
        (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) (inf_le_right.trans inf_le_left)))

private theorem codedBinary_subset_omega (code : bSet B) (tag : ℕ) :
    (⊤ : B) ≤ codedDerivationBinary code tag ⊆ᴮ bSet.prod bSet.omega bSet.omega := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro p
  rw [← deduction,top_inf_eq,bSet.mem_unfold]
  apply iSup_le
  rintro ⟨i,j⟩
  exact bSet.mem_congr (bSet.bv_symm inf_le_right) bSet.bv_refl
    (bSet.prod_mem bSet.of_nat_mem_omega bSet.of_nat_mem_omega)

theorem codedChildren_indexed (code F x : bSet B) (i : ℕ) :
    derivationChildUnion (codedNodes code) (codedEdges code) F (bSet.of_nat i) x =
      ⨆ j : ℕ, (codedDerivationBit code 0 j 0 ⊓ codedDerivationBit code 1 j i) ⊓
        derivationBit F (bSet.of_nat j) x := by
  unfold derivationChildUnion
  simp only [inf_assoc]
  change (⨆ b : bSet B, (b ∈ᴮ weightedNatName (fun j => codedDerivationBit code 0 j 0)) ⊓
    ((bSet.pair b (bSet.of_nat i) ∈ᴮ codedEdges code) ⊓ (bSet.pair b x ∈ᴮ F))) = _
  rw [weightedNatName_exists _ _ (bSet.B_ext_inf bSet.B_ext_pair_mem_left bSet.B_ext_pair_mem_left)]
  simp only [codedDerivationBinary_mem,derivationBit]

/-- Scalar value of the generator references at a checked node. -/
def codedGeneratorOutput (generators code : bSet B) (i : ℕ) (x : bSet B) : B :=
  ⨆ j : ℕ, codedDerivationBit code 4 i j ⊓
    ⨆ A : bSet B, (bSet.pair (bSet.of_nat j) A ∈ᴮ generators) ⊓ (x ∈ᴮ A)

private theorem codedGeneratorOutput_named (generators code : bSet B) (i : ℕ) (x : bSet B) :
    (⨆ j : bSet B, (bSet.pair (bSet.of_nat i) j ∈ᴮ codedGeneratorReferences code) ⊓
      ⨆ A : bSet B, (bSet.pair j A ∈ᴮ generators) ⊓ (x ∈ᴮ A)) =
      codedGeneratorOutput generators code i x := by
  let Q (j : bSet B) := (bSet.pair (bSet.of_nat i) j ∈ᴮ codedGeneratorReferences code) ⊓
    ⨆ A : bSet B, (bSet.pair j A ∈ᴮ generators) ⊓ (x ∈ᴮ A)
  have hQ : bSet.B_ext Q := bSet.B_ext_inf bSet.B_ext_pair_mem_right
    (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_pair_mem_left bSet.B_ext_const))
  have hq (j : bSet B) : Q j ≤ j ∈ᴮ bSet.omega :=
    (bSet.mem_prod_iff.mp (bSet.mem_of_mem_subset (le_top.trans (codedBinary_subset_omega code 4)) inf_le_left)).2
  change (⨆ j : bSet B, Q j) = _
  rw [show (⨆ j : bSet B, Q j) = (⨆ j : bSet B, (j ∈ᴮ bSet.omega) ⊓ Q j) from
    iSup_congr (fun j => le_antisymm (le_inf (hq j) le_rfl) inf_le_right)]
  rw [omega_indexed_exists Q hQ]
  simp only [Q,codedGeneratorOutput,codedDerivationBinary_mem]

theorem codedDerivationLeafBits_indexed (X generators code : bSet B) (i : ℕ) (x : bSet B) :
    derivationBit (codedDerivationLeafBits X generators code) (bSet.of_nat i) x =
      (codedDerivationBit code 0 i 0 ⊓ (x ∈ᴮ X)) ⊓ codedGeneratorOutput generators code i x := by
  let V (i : ℕ) (x : bSet B) := ⨆ j : bSet B, (bSet.pair (bSet.of_nat i) j ∈ᴮ codedGeneratorReferences code) ⊓
    ⨆ A : bSet B, (bSet.pair j A ∈ᴮ generators) ⊓ (x ∈ᴮ A)
  have hV (i : ℕ) : bSet.B_ext (V i) := bSet.B_ext_iSup
    (h := fun _ => bSet.B_ext_inf bSet.B_ext_const
      (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_left)))
  exact (namedNatRows_mem X (fun i => codedDerivationBit code 0 i 0) V hV i x).trans
    (congrArg (fun a => (codedDerivationBit code 0 i 0 ⊓ (x ∈ᴮ X)) ⊓ a)
      (codedGeneratorOutput_named generators code i x))

/-- The decoded valuation equation for one natural node, with explicit
Boolean weights for its child edges and generator references. -/
def indexedDerivationNodeValue (X generators code : bSet B) (V : ℕ → bSet B → B) (i : ℕ) (x : bSet B) : B :=
  let children := ⨆ j : ℕ, (codedDerivationBit code 0 j 0 ⊓ codedDerivationBit code 1 j i) ⊓ V j x
  let leaves := codedDerivationBit code 2 i 0
  let neg := codedDerivationBit code 3 i 0
  let generator := (codedDerivationBit code 0 i 0 ⊓ (x ∈ᴮ X)) ⊓ codedGeneratorOutput generators code i x
  (leaves ⊓ generator) ⊔ (leavesᶜ ⊓ ((neg ⊓ childrenᶜ) ⊔ (negᶜ ⊓ children)))

private theorem derivationNode_ext (L M F N E W x : bSet B) :
    bSet.B_ext (fun a => derivationNodeValue L M F a x (derivationChildUnion N E W a x)) := by
  have hChild : bSet.B_ext (fun a => derivationChildUnion N E W a x) :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)
      bSet.B_ext_const)
  have hL : bSet.B_ext (fun a => a ∈ᴮ L) := bSet.B_ext_mem_left
  have hM : bSet.B_ext (fun a => a ∈ᴮ M) := bSet.B_ext_mem_left
  unfold derivationNodeValue derivationBit
  exact bSet.B_ext_sup (h₁ := bSet.B_ext_inf hL bSet.B_ext_pair_mem_left)
    (h₂ := bSet.B_ext_inf (bSet.B_ext_neg (h := hL))
      (bSet.B_ext_sup (h₁ := bSet.B_ext_inf hM (bSet.B_ext_neg (h := hChild)))
        (h₂ := bSet.B_ext_inf (bSet.B_ext_neg (h := hM)) hChild)))

/-- Evaluation of the actual decoded relation is equivalent to the
checked-index equations, for every internal source point. -/
theorem codedDerivationEvaluation_indexed (X generators code F : bSet B) :
    codedDerivationEvaluation X generators code F =
      ⨅ i : ℕ, codedDerivationBit code 0 i 0 ⟹ ⨅ x : bSet B, (x ∈ᴮ X) ⟹
        biimp (derivationBit F (bSet.of_nat i) x)
          (indexedDerivationNodeValue X generators code (fun j => derivationBit F (bSet.of_nat j)) i x) := by
  let N := codedNodes code
  let E := codedEdges code
  let L := codedLeaves code
  let M := codedNegative code
  let V := codedDerivationLeafBits X generators code
  let P (a : bSet B) := ⨅ x : bSet B, (x ∈ᴮ X) ⟹ biimp (derivationBit F a x)
    (derivationNodeValue L M V a x (derivationChildUnion N E F a x))
  have hP : bSet.B_ext P := bSet.B_ext_iInf (h := fun x => by
    have hStep := derivationNode_ext L M V N E F x
    have hHere : bSet.B_ext (fun a => derivationBit F a x) := bSet.B_ext_pair_mem_left
    exact bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_inf
      (bSet.B_ext_imp (h₁ := hHere) (h₂ := hStep)) (bSet.B_ext_imp (h₁ := hStep) (h₂ := hHere))))
  change (⨅ a : bSet B, (a ∈ᴮ weightedNatName (fun i => codedDerivationBit code 0 i 0)) ⟹ P a) = _
  rw [weightedNatName_forall _ P hP]
  apply iInf_congr
  intro i
  unfold P derivationNodeValue indexedDerivationNodeValue L M V N E
  simp only [codedDerivationUnary_mem,codedDerivationLeafBits_indexed,codedChildren_indexed]

#print axioms namedNatRows_mem
#print axioms codedChildren_indexed
#print axioms codedDerivationLeafBits_indexed
#print axioms codedDerivationEvaluation_indexed

end A4CH

