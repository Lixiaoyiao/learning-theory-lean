import A4CHNamedReferenceGraph

/-! An actual internal probability graph and named zero-mass family
from a coherent mass law on an internal sigma family. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The measure graph contains the canonical indexed pairs under their
domain membership weights and the chosen Boolean condition. -/
def namedProbabilityGraphOfMass (G : B) (σ : bSet B) (μ : bSet B → bSet B) : bSet B :=
  bSet.mk σ.type (fun i => bSet.pair (σ.func i) (μ (σ.func i))) (fun i => G ⊓ σ.bval i)

theorem namedProbabilityGraphOfMass_mem {G : B} {σ : bSet B} {μ : bSet B → bSet B}
    (hμ : ∀ U V : bSet B, G ⊓ (U =ᴮ V) ≤ μ U =ᴮ μ V) (U m : bSet B) :
    (bSet.pair U m ∈ᴮ namedProbabilityGraphOfMass G σ μ) = (G ⊓ (U ∈ᴮ σ)) ⊓ (m =ᴮ μ U) := by
  unfold namedProbabilityGraphOfMass
  nth_rw 1 [bSet.mem_unfold]
  change (⨆ i : σ.type, (G ⊓ σ.bval i) ⊓
    (bSet.pair U m =ᴮ bSet.pair (σ.func i) (μ (σ.func i)))) = _
  apply le_antisymm
  · apply iSup_le
    intro i
    let Δ := (G ⊓ σ.bval i) ⊓ (bSet.pair U m =ᴮ bSet.pair (σ.func i) (μ (σ.func i)))
    have hEq := bSet.pair_eq_pair_iff.mp
      (inf_le_right : Δ ≤ bSet.pair U m =ᴮ bSet.pair (σ.func i) (μ (σ.func i)))
    have hG : Δ ≤ G := inf_le_left.trans inf_le_left
    have hU : Δ ≤ U ∈ᴮ σ :=
      (le_inf (inf_le_left.trans inf_le_right) hEq.1).trans
        ((le_iSup (fun j : σ.type => σ.bval j ⊓ (U =ᴮ σ.func j)) i).trans_eq (bSet.mem_unfold).symm)
    have hM : Δ ≤ m =ᴮ μ U :=
      bSet.bv_trans hEq.2 (bSet.bv_symm ((le_inf hG hEq.1).trans (hμ U (σ.func i))))
    exact le_inf (le_inf hG hU) hM
  · rw [bSet.mem_unfold (u := U) (v := σ),inf_iSup_eq',iSup_inf_eq']
    apply iSup_le
    intro i
    apply le_iSup_of_le i
    have hEq : (G ⊓ (σ.bval i ⊓ (U =ᴮ σ.func i))) ⊓ (m =ᴮ μ U) ≤ U =ᴮ σ.func i :=
      inf_le_left.trans (inf_le_right.trans inf_le_right)
    exact le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans (inf_le_right.trans inf_le_left)))
      (bSet.pair_congr hEq (bSet.bv_trans inf_le_right
        ((le_inf (inf_le_left.trans inf_le_left) hEq).trans (hμ U (σ.func i)))))

theorem namedProbabilityGraphOfMass_function {G : B} {σ : bSet B} {μ : bSet B → bSet B}
    (hμ : ∀ U V : bSet B, G ⊓ (U =ᴮ V) ≤ μ U =ᴮ μ V)
    (hType : ∀ U, G ⊓ (U ∈ᴮ σ) ≤ μ U ∈ᴮ roundedCutCarrier B) :
    G ≤ bSet.is_function σ (roundedCutCarrier B) (namedProbabilityGraphOfMass G σ μ) := by
  have hmem := namedProbabilityGraphOfMass_mem (σ := σ) hμ
  refine le_inf (le_inf ?_ ?_) ?_
  · unfold bSet.is_func
    apply le_iInf; intro U
    apply le_iInf; intro V
    apply le_iInf; intro u
    apply le_iInf; intro v
    rw [← deduction,← deduction]
    let graph := namedProbabilityGraphOfMass G σ μ
    let Δ := (G ⊓ ((bSet.pair U u ∈ᴮ graph) ⊓ (bSet.pair V v ∈ᴮ graph))) ⊓ (U =ᴮ V)
    change Δ ≤ u =ᴮ v
    have hu : Δ ≤ u =ᴮ μ U :=
      ((inf_le_left.trans (inf_le_right.trans inf_le_left)).trans_eq (hmem U u)).trans inf_le_right
    have hv : Δ ≤ v =ᴮ μ V :=
      ((inf_le_left.trans (inf_le_right.trans inf_le_right)).trans_eq (hmem V v)).trans inf_le_right
    exact bSet.bv_trans hu (bSet.bv_trans ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (hμ U V))
      (bSet.bv_symm hv))
  · apply le_iInf
    intro U
    rw [← deduction]
    exact le_iSup_of_le (μ U) (le_inf (hType U) (by rw [hmem]; exact le_inf le_rfl bSet.bv_refl))
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro p
    rw [← deduction]
    change G ⊓ (p ∈ᴮ namedProbabilityGraphOfMass G σ μ) ≤ _
    unfold namedProbabilityGraphOfMass
    rw [bSet.mem_unfold,inf_iSup_eq']
    apply iSup_le
    intro i
    let Δ := G ⊓ ((G ⊓ σ.bval i) ⊓ (p =ᴮ bSet.pair (σ.func i) (μ (σ.func i))))
    have hU : Δ ≤ σ.func i ∈ᴮ σ :=
      (inf_le_right.trans (inf_le_left.trans inf_le_right)).trans (bSet.mem_mk' σ i)
    have hT := (le_inf (inf_le_left : Δ ≤ G) hU).trans (hType (σ.func i))
    exact bSet.mem_congr (bSet.bv_symm (inf_le_right.trans inf_le_right)) bSet.bv_refl (bSet.prod_mem hU hT)

/-- The zero-mass part of the sigma family is defined by actual
membership of the zero-value pair in the probability graph. -/
def namedProbabilityZeroFamily (σ graph : bSet B) : bSet B :=
  bSet.subset.mk (u := σ) (fun i => bSet.pair (σ.func i) (checkedCut 0) ∈ᴮ graph)

theorem namedProbabilityZeroFamily_mem (σ graph U : bSet B) :
    (U ∈ᴮ namedProbabilityZeroFamily σ graph) =
      (U ∈ᴮ σ) ⊓ (bSet.pair U (checkedCut 0) ∈ᴮ graph) :=
  comprehension_mem_value σ _ bSet.B_ext_pair_mem_left U

theorem countableCutSup_congr_on {G : B} {a b : ℕ → bSet B}
    (h : ∀ n, G ≤ a n =ᴮ b n) :
    G ≤ countableCutSup a =ᴮ countableCutSup b := by
  apply namedCut_eq_of_checked_mem (C := countableCutSup a) (D := countableCutSup b)
    (le_top.trans (cutName_subset _)) (le_top.trans (cutName_subset _))
  intro q
  rw [countableCutSup_mem,countableCutSup_mem,inf_iSup_eq',inf_iSup_eq']
  apply iSup_congr
  intro n
  exact le_antisymm
    (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (inf_le_left.trans (h n)) inf_le_right))
    (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans (h n))) inf_le_right))

set_option maxHeartbeats 1050000 in
/-- For a disjoint sequence, measurability of all finite cumulative
unions already implies measurability of the original terms. -/
theorem namedEvent_mem_of_disjoint_prefixes {G : B} {X σ : bSet B} (E : ℕ → bSet B)
    (hσ : G ≤ sigmaFamilyValue X σ)
    (hP : ∀ n, G ≤ namedChargePrefix E n ∈ᴮ σ)
    (hD : ∀ i j, i ≠ j → G ≤ namedDisjointValue (E i) (E j)) (n : ℕ) :
    G ≤ E n ∈ᴮ σ := by
  let P := namedChargePrefix E
  have hEq : G ≤ namedRelativeComplement (P (n+1)) (P n) =ᴮ E n := by
    apply namedEvent_eq_of_mem
    intro z
    have hU' : (z ∈ᴮ P (n+1)) = (z ∈ᴮ namedUnion₂ (P n) (E n)) := by
      have he := namedChargePrefix_succ E n
      exact le_antisymm (bSet.mem_congr bSet.bv_refl (le_top.trans (bSet.bv_symm he)) le_rfl)
        (bSet.mem_congr bSet.bv_refl (le_top.trans he) le_rfl)
    show G ⊓ (z ∈ᴮ namedRelativeComplement (P (n+1)) (P n)) = G ⊓ (z ∈ᴮ E n)
    rw [namedRelativeComplement_mem,hU',namedUnion₂_mem,inf_sup_right,inf_compl_eq_bot,bot_sup_eq,← inf_assoc]
    apply inf_eq_left.mpr
    rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
    unfold P namedChargePrefix
    rw [namedIndexedUnion_mem,inf_iSup_eq']
    apply iSup_le
    intro i
    have hDis : G ≤ ((z ∈ᴮ E i.val) ⊓ (z ∈ᴮ E n)) ⟹ (⊥ : B) :=
      (hD i.val n (ne_of_lt i.isLt)).trans (iInf_le _ z)
    exact (le_inf (inf_le_left.trans inf_le_left |>.trans hDis)
      (le_inf inf_le_right (inf_le_left.trans inf_le_right))).trans bv_imp_elim
  exact bSet.mem_congr hEq bSet.bv_refl (namedEventDifference_sigma hσ (hP (n+1)) (hP n))

#print axioms namedProbabilityGraphOfMass_mem
#print axioms namedProbabilityGraphOfMass_function
#print axioms namedEvent_mem_of_disjoint_prefixes

end A4CH
