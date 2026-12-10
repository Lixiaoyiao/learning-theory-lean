import A4CHBorelRealDecoder

/-! A single generator already has a one-node, valid real derivation code. -/

open Lattice
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def zeroLeafWord (tag j : ℕ) : ℕ := Nat.pair tag (Nat.pair 0 j)

private def leafWeight {B : Type} [NontrivialCompleteBooleanAlgebra B] (k n : ℕ) : B :=
  if n = zeroLeafWord 0 0 ∨ n = zeroLeafWord 2 0 ∨ n = zeroLeafWord 4 k then ⊤ else ⊥

/-- The only active node is the root, marked as a leaf and assigned
the checked generator index `k`. -/
def groundGeneratorLeafCode (k : ℕ) : bSet B :=
  bSet.mk ℕ bSet.of_nat (leafWeight k)

private theorem leafCode_mem (k n : ℕ) :
    ((bSet.of_nat n : bSet B) ∈ᴮ groundGeneratorLeafCode k) = leafWeight k n := by
  rw [bSet.mem_unfold]
  change (⨆ m : ℕ, leafWeight k m ⊓ ((bSet.of_nat n : bSet B) =ᴮ bSet.of_nat m)) = _
  apply le_antisymm _ (le_iSup_of_le n (le_inf le_rfl bSet.bv_refl))
  apply iSup_le
  intro m
  by_cases h : n = m
  · subst m
    exact inf_le_left
  · exact inf_le_right.trans ((bSet.of_nat_inj' h).le.trans bot_le)

private theorem leafCode_real (k : ℕ) : (⊤ : B) ≤ (groundGeneratorLeafCode k : bSet B) ∈ᴮ binaryReals := by
  apply bSet.bv_powerset_spec.mp
  rw [bSet.subset_unfold']
  apply le_iInf
  intro z
  rw [← deduction,top_inf_eq,bSet.mem_unfold]
  apply iSup_le
  intro i
  exact bSet.mem_congr (bSet.bv_symm inf_le_right) bSet.bv_refl (le_top.trans bSet.of_nat_mem_omega)

private theorem rootBit (k i : ℕ) :
    (codedDerivationBit (groundGeneratorLeafCode k : bSet B) 0 i 0) = if i = 0 then ⊤ else ⊥ := by
  rw [codedDerivationBit,leafCode_mem]
  simp [leafWeight,zeroLeafWord]

private theorem leafBit (k i : ℕ) :
    (codedDerivationBit (groundGeneratorLeafCode k : bSet B) 2 i 0) = if i = 0 then ⊤ else ⊥ := by
  rw [codedDerivationBit,leafCode_mem]
  simp [leafWeight,zeroLeafWord]

private theorem edgeBit (k i j : ℕ) :
    (codedDerivationBit (groundGeneratorLeafCode k : bSet B) 1 i j) = ⊥ := by
  rw [codedDerivationBit,leafCode_mem]
  simp [leafWeight,zeroLeafWord]

private theorem referenceBit (k i j : ℕ) :
    (codedDerivationBit (groundGeneratorLeafCode k : bSet B) 4 i j) = if i = 0 ∧ j = k then ⊤ else ⊥ := by
  rw [codedDerivationBit,leafCode_mem]
  simp [leafWeight,zeroLeafWord]

private theorem leafCode_nodesAreLeaves (k : ℕ) (a : bSet B) :
    (a ∈ᴮ codedNodes (groundGeneratorLeafCode k)) = (a ∈ᴮ codedLeaves (groundGeneratorLeafCode k)) := by
  rw [bSet.mem_unfold,bSet.mem_unfold]
  change (⨆ i : ℕ, codedDerivationBit (groundGeneratorLeafCode k) 0 i 0 ⊓ (a =ᴮ bSet.of_nat i)) =
    ⨆ i : ℕ, codedDerivationBit (groundGeneratorLeafCode k) 2 i 0 ⊓ (a =ᴮ bSet.of_nat i)
  simp only [rootBit,leafBit]

private theorem leafCode_wellFounded (k : ℕ) : (⊤ : B) ≤
    wellFoundedDependencyValue (codedNodes (groundGeneratorLeafCode k : bSet B)) (codedEdges (groundGeneratorLeafCode k)) := by
  have hNoEdge (p : bSet B) : (p ∈ᴮ codedEdges (groundGeneratorLeafCode k)) ≤ ⊥ := by
    rw [bSet.mem_unfold]
    change (⨆ a : ℕ × ℕ, codedDerivationBit (groundGeneratorLeafCode k) 1 a.1 a.2 ⊓
      (p =ᴮ bSet.pair (bSet.of_nat a.1) (bSet.of_nat a.2))) ≤ ⊥
    simp only [edgeBit,bot_inf_eq,iSup_bot,le_rfl]
  unfold wellFoundedDependencyValue
  apply le_iInf
  intro U
  rw [← deduction,← deduction]
  refine inf_le_right.trans (iSup_le fun a => ?_)
  apply le_iSup_of_le a
  apply le_inf le_rfl
  apply le_iInf
  intro b
  rw [← deduction]
  have hc := compl_le_compl (hNoEdge (bSet.pair b a))
  rw [compl_bot] at hc
  exact le_top.trans hc

private theorem leafCode_referenceIndex {k : ℕ} (a i : bSet B) :
    (bSet.pair a i ∈ᴮ codedGeneratorReferences (groundGeneratorLeafCode k)) ≤ i =ᴮ bSet.of_nat k := by
  rw [bSet.mem_unfold]
  change (⨆ p : ℕ × ℕ, codedDerivationBit (groundGeneratorLeafCode k) 4 p.1 p.2 ⊓
      (bSet.pair a i =ᴮ bSet.pair (bSet.of_nat p.1) (bSet.of_nat p.2))) ≤ _
  apply iSup_le
  rintro ⟨m,n⟩
  by_cases h : m = 0 ∧ n = k
  · obtain ⟨rfl,rfl⟩ := h
    exact inf_le_right.trans bSet.eq_of_eq_pair_right
  · simp only [referenceBit,if_neg h,bot_inf_eq,bot_le]

private theorem leafCode_root_ref (k : ℕ) :
    (⊤ : B) ≤ bSet.pair (bSet.of_nat 0) (bSet.of_nat k) ∈ᴮ
      codedGeneratorReferences (groundGeneratorLeafCode k : bSet B) := by
  rw [codedDerivationBinary_mem,referenceBit,if_pos ⟨rfl,rfl⟩]

private theorem leafCode_evaluates (k : ℕ) (X generators : bSet B) :
    (⊤ : B) ≤ codedDerivationEvaluation X generators (groundGeneratorLeafCode k)
      (codedDerivationLeafBits X generators (groundGeneratorLeafCode k)) := by
  let code : bSet B := groundGeneratorLeafCode k
  let F := codedDerivationLeafBits X generators code
  unfold codedDerivationEvaluation derivationEvaluationValue
  apply le_iInf
  intro a
  rw [← deduction,top_inf_eq]
  apply le_iInf
  intro x
  rw [← deduction]
  let Δ := (a ∈ᴮ codedNodes code) ⊓ (x ∈ᴮ X)
  let p := derivationBit F a x
  let q := derivationChildUnion (codedNodes code) (codedEdges code) F a x
  let L := a ∈ᴮ codedLeaves code
  let M := a ∈ᴮ codedNegative code
  have hL : Δ ≤ L := inf_le_left.trans_eq (leafCode_nodesAreLeaves k a)
  change Δ ≤ biimp p ((L ⊓ p) ⊔ (Lᶜ ⊓ ((M ⊓ qᶜ) ⊔ (Mᶜ ⊓ q))))
  apply le_inf
  · rw [← deduction]
    exact (le_inf (inf_le_left.trans hL) inf_le_right).trans le_sup_left
  · rw [← deduction,inf_sup_left]
    apply sup_le (inf_le_right.trans inf_le_right)
    have hFalse : Δ ⊓ (Lᶜ ⊓ ((M ⊓ qᶜ) ⊔ (Mᶜ ⊓ q))) ≤ ⊥ :=
      bv_absurd L (inf_le_left.trans hL) (inf_le_right.trans inf_le_left)
    exact hFalse.trans bot_le

private theorem leafCode_result_generator {Γ : B} {X generators A : bSet B} (k : ℕ)
    (hFunc : Γ ≤ bSet.is_func generators) (hA : Γ ≤ A ⊆ᴮ X)
    (hLookup : Γ ≤ bSet.pair (bSet.of_nat k) A ∈ᴮ generators) :
    Γ ≤ namedDerivationResult X (codedDerivationLeafBits X generators (groundGeneratorLeafCode k))
      (bSet.of_nat 0) =ᴮ A := by
  let code : bSet B := groundGeneratorLeafCode k
  let N := codedNodes code
  let U := bSet.prod N X
  let w (p : U.type) : B :=
    ⨆ i : bSet B, (bSet.pair (N.func p.1) i ∈ᴮ codedGeneratorReferences code) ⊓
      ⨆ C : bSet B, (bSet.pair i C ∈ᴮ generators) ⊓ (X.func p.2 ∈ᴮ C)
  let F := codedDerivationLeafBits X generators code
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedDerivationResult_mem]
    let Δ := Γ ⊓ ((x ∈ᴮ X) ⊓ derivationBit F (bSet.of_nat 0) x)
    have hF : Δ ≤ bSet.pair (bSet.of_nat 0) x ∈ᴮ bSet.subset.mk (u := U) w := inf_le_right.trans inf_le_right
    have hWitness := bSet.mem_subset.mk_iff.mp hF
    refine (le_inf le_rfl hWitness).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    rintro ⟨n,j⟩
    let p : U.type := (n,j)
    let Ξ := Δ ⊓ ((bSet.pair (bSet.of_nat 0) x =ᴮ U.func p) ⊓ (w p ⊓ U.bval p))
    have hXeq : Ξ ≤ x =ᴮ X.func j :=
      (inf_le_right.trans inf_le_left).trans bSet.eq_of_eq_pair_right
    have hw : Ξ ≤ w p := inf_le_right.trans (inf_le_right.trans inf_le_left)
    refine (le_inf le_rfl hw).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    let Ω := Ξ ⊓ ((bSet.pair (N.func n) i ∈ᴮ codedGeneratorReferences code) ⊓
      ⨆ C : bSet B, (bSet.pair i C ∈ᴮ generators) ⊓ (X.func j ∈ᴮ C))
    have hi : Ω ≤ i =ᴮ bSet.of_nat k :=
      (inf_le_right.trans inf_le_left).trans (leafCode_referenceIndex (N.func n) i)
    have hAny : Ω ≤ ⨆ C : bSet B, (bSet.pair i C ∈ᴮ generators) ⊓ (X.func j ∈ᴮ C) :=
      inf_le_right.trans inf_le_right
    refine (le_inf le_rfl hAny).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro C
    let Z := Ω ⊓ ((bSet.pair i C ∈ᴮ generators) ⊓ (X.func j ∈ᴮ C))
    have hΓ : Z ≤ Γ := inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
    have hCA : Z ≤ C =ᴮ A := bSet.eq_of_is_func_of_eq (hΓ.trans hFunc)
      (inf_le_left.trans hi) (inf_le_right.trans inf_le_left) (hΓ.trans hLookup)
    exact bSet.mem_congr (bSet.bv_symm (inf_le_left.trans (inf_le_left.trans hXeq))) hCA
      (inf_le_right.trans inf_le_right)
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedDerivationResult_mem]
    let Δ := Γ ⊓ (x ∈ᴮ A)
    have hX : Δ ≤ x ∈ᴮ X := bSet.mem_of_mem_subset (inf_le_left.trans hA) inf_le_right
    apply le_inf hX
    rw [bSet.mem_unfold] at hX
    refine (le_inf le_rfl hX).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro j
    let p : U.type := ((0:ℕ),j)
    let Ξ := Δ ⊓ (X.bval j ⊓ (x =ᴮ X.func j))
    have hΓ : Ξ ≤ Γ := inf_le_left.trans inf_le_left
    have hxEq : Ξ ≤ x =ᴮ X.func j := inf_le_right.trans inf_le_right
    have hw : Ξ ≤ w p := le_iSup_of_le (bSet.of_nat k) (le_inf (le_top.trans (leafCode_root_ref k))
      (le_iSup_of_le A (le_inf (hΓ.trans hLookup)
        (bSet.mem_congr hxEq bSet.bv_refl (inf_le_left.trans inf_le_right)))))
    apply bSet.mem_subset.mk_iff.mpr
    apply le_iSup_of_le p
    have hb : Ξ ≤ U.bval p := by
      change Ξ ≤ codedDerivationBit code 0 0 0 ⊓ X.bval j
      rw [rootBit,if_pos rfl,top_inf_eq]
      exact inf_le_right.trans inf_le_left
    exact le_inf (bSet.pair_congr bSet.bv_refl hxEq) (le_inf hw hb)

/-- Every checked index of the actual generator graph has a valid
singleton derivation whose evaluated root is exactly that generator. -/
theorem groundGeneratorLeafCode_correct {Γ : B} {X generators A : bSet B} (k : ℕ)
    (hFunc : Γ ≤ bSet.is_func generators) (hA : Γ ≤ A ⊆ᴮ X)
    (hLookup : Γ ≤ bSet.pair (bSet.of_nat k) A ∈ᴮ generators) :
    Γ ≤ codedDerivationValue X generators (groundGeneratorLeafCode k) A := by
  let code : bSet B := groundGeneratorLeafCode k
  let F := codedDerivationLeafBits X generators code
  have hRoot : (⊤ : B) ≤ bSet.of_nat 0 ∈ᴮ codedNodes code := by
    rw [codedDerivationUnary_mem,rootBit,if_pos rfl]
  have hShape : Γ ≤ codedDerivationShape code := le_inf
    (le_inf (le_top.trans (leafCode_real k)) (le_top.trans (leafCode_wellFounded k))) (le_top.trans hRoot)
  exact le_inf hShape (le_iSup_of_le F (le_inf (le_top.trans (leafCode_evaluates k X generators))
    (bSet.bv_symm (leafCode_result_generator k hFunc hA hLookup))))

/-- Every generator in the range of the internal natural-indexed graph
has a real leaf code, even under conditions where its index is mixed. -/
theorem namedGenerator_hasLeafCode {Γ : B} {X generators A : bSet B}
    (hFunc : Γ ≤ bSet.is_func generators) (hA : Γ ≤ A ⊆ᴮ X)
    (hIndex : Γ ≤ ⨆ i : bSet B, (i ∈ᴮ bSet.omega) ⊓ (bSet.pair i A ∈ᴮ generators)) :
    Γ ≤ ⨆ code : bSet B, codedDerivationValue X generators code A := by
  rw [← bSet.bounded_exists (v := (bSet.omega : bSet B))
    (ϕ := fun i => bSet.pair i A ∈ᴮ generators) (h_congr := bSet.B_ext_pair_mem_left)] at hIndex
  simp only [bSet.omega_bval,bSet.omega_func,top_inf_eq] at hIndex
  refine (le_inf le_rfl hIndex).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro k
  exact le_iSup_of_le (groundGeneratorLeafCode k.down)
    (groundGeneratorLeafCode_correct k.down (inf_le_left.trans hFunc) (inf_le_left.trans hA) inf_le_right)

#print axioms groundGeneratorLeafCode_correct
#print axioms namedGenerator_hasLeafCode

end A4CH
