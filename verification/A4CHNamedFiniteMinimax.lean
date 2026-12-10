import A4CHRationalFiniteGame
import A4CHCutApproximation
import A4CHFiniteWeightedCuts

/-! Finite-game minimax inside the Boolean models on actual payoff cuts.
The mixed policy is rational on each local condition, but the payoff
matrix itself can contain new real names. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem finiteWeightedCut_below_checked {I : Type} [Fintype I] {Γ : B} (p : RationalPrior I)
    (C : I → bSet B) (q : I → ℚ) (hC : ∀ i, Γ ≤ C i ⊆ᴮ checkedCut (q i)) :
    Γ ≤ finiteWeightedCut p.mass C ⊆ᴮ checkedCut (p.expect q) :=
  bSet.bv_rw'' (le_top.trans (finiteWeightedCut_checked p.mass q p.nonneg))
    (finiteWeightedCut_mono p.mass C (fun i => checkedCut (q i)) hC) bSet.B_ext_subset_right

theorem checked_below_finiteWeightedCut {I : Type} [Fintype I] {Γ : B} (p : RationalPrior I)
    (C : I → bSet B) (q : I → ℚ) (hC : ∀ i, Γ ≤ checkedCut (q i) ⊆ᴮ C i) :
    Γ ≤ checkedCut (p.expect q) ⊆ᴮ finiteWeightedCut p.mass C :=
  bSet.bv_rw'' (le_top.trans (finiteWeightedCut_checked p.mass q p.nonneg))
    (finiteWeightedCut_mono p.mass (fun i => checkedCut (q i)) C hC) bSet.B_ext_subset_left

theorem RationalPrior.expect_add_const {I : Type} [Fintype I] (p : RationalPrior I) (f : I → ℚ) (a : ℚ) :
    p.expect (fun i => f i + a) = p.expect f + a := by
  simp only [RationalPrior.expect,mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,p.total,one_mul]

set_option maxHeartbeats 1300000 in
/-- If each rational prior sees a best pure policy of accuracy at least c,
one rational mixture can simultaneously guarantee any smaller a locally.
The cover statement is sufficient for finite feasibility in the Boolean
compactness argument. -/
theorem namedFiniteMinimax_mixedPolicy {I P : Type} [Fintype I] [Fintype P] [Nonempty P]
    {Γ : B} (C : I → P → bSet B)
    (hType : ∀ i p, Γ ≤ C i p ∈ᴮ roundedCutCarrier B)
    (hLo : ∀ i p, Γ ≤ checkedCut 0 ⊆ᴮ C i p)
    (hHi : ∀ i p, Γ ≤ C i p ⊆ᴮ checkedCut 1)
    {a c : ℚ} (hac : a < c)
    (hPrior : ∀ π : RationalPrior I, Γ ≤ ⨆ p : P, checkedCut c ⊆ᴮ finiteWeightedCut π.mass (fun i => C i p)) :
    Γ ≤ ⨆ p : RationalPrior P, ⨅ i, checkedCut a ⊆ᴮ finiteWeightedCut p.mass (C i) := by
  let d : ℚ := (a+c)/2
  have hd : a < d ∧ d < c := by dsimp [d]; constructor <;> linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1 : ℚ) (1/(c-d)))
  have hmQ : (0 : ℚ) < m := zero_lt_one.trans ((le_max_left _ _).trans_lt hm)
  have hmN : 0 < m := by exact_mod_cast hmQ
  have hMesh : (1 : ℚ)/m < c-d := by
    have hpos : 0 < c-d := sub_pos.mpr hd.2
    have h := (div_lt_iff₀ hpos).mp ((le_max_right _ _).trans_lt hm)
    exact (div_lt_iff₀ hmQ).mpr (by rwa [mul_comm])
  let cell (J : I × P → Fin (m+1)) : B := ⨅ v, cutMeshCell m (J v).val (C v.1 v.2)
  have hCover : Γ ≤ ⨆ J : I × P → Fin (m+1), cell J :=
    finite_cutMesh_cover m hmN (fun v : I × P => C v.1 v.2)
      (fun v => hType v.1 v.2) (fun v => hLo v.1 v.2) (fun v => hHi v.1 v.2)
  refine (le_inf le_rfl hCover).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro J
  let Δ := Γ ⊓ cell J
  let L (i : I) (p : P) := cutMeshValue m (J (i,p)).val
  have hLow (i : I) (p : P) : Δ ≤ checkedCut (L i p) ⊆ᴮ C i p :=
    (inf_le_right.trans (iInf_le _ (i,p))).trans inf_le_left
  have hHigh (i : I) (p : P) : Δ ≤ C i p ⊆ᴮ checkedCut (L i p + 1/(m:ℚ)) := by
    have h := (inf_le_right.trans (iInf_le (fun v => cutMeshCell m (J v).val (C v.1 v.2)) (i,p)) :
      Δ ≤ cutMeshCell m (J (i,p)).val (C i p)).trans inf_le_right
    change Δ ≤ C i p ⊆ᴮ checkedCut (cutMeshValue m ((J (i,p)).val+1)) at h
    rw [cutMeshValue_succ] at h
    exact h
  by_cases hbot : Δ = ⊥
  · change Δ ≤ _
    rw [hbot]
    exact bot_le
  have hNative (π : RationalPrior I) : ∃ p : P, d ≤ π.expect (fun i => L i p) := by
    by_contra! hFail
    have hB : Δ ≤ ⨆ p : P, checkedCut c ⊆ᴮ finiteWeightedCut π.mass (fun i => C i p) :=
      inf_le_left.trans (hPrior π)
    apply hbot
    apply bot_unique
    refine (le_inf le_rfl hB).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro p
    have hUpper := finiteWeightedCut_below_checked π (fun i => C i p) (fun i => L i p + 1/(m:ℚ))
      (fun i => hHigh i p)
    rw [RationalPrior.expect_add_const] at hUpper
    have hNeg : ¬ c ≤ π.expect (fun i => L i p) + 1/(m:ℚ) := by linarith [hMesh,hFail p]
    refine (bSet.subset_trans' inf_le_right (inf_le_left.trans hUpper)).trans_eq ?_
    rw [checkedCut_subset_checked,if_neg hNeg]
  have hRange (i : I) (p : P) : 0 ≤ (L i p : ℝ) ∧ (L i p : ℝ) ≤ 1 := by
    have h := cutMeshValue_bounds m (J (i,p)) hmN
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  have hCast : (a : ℝ) < d := by exact_mod_cast hd.1
  obtain ⟨p,hp⟩ := finite_rational_mixed_policy (fun i j => (L i j : ℝ)) hRange hCast (fun π => by
    obtain ⟨j,hj⟩ := hNative π
    refine ⟨j,?_⟩
    rw [← π.cast_expect]
    exact_mod_cast hj)
  apply le_iSup_of_le p
  apply le_iInf
  intro i
  have hA : a ≤ p.expect (L i) := by
    apply le_of_lt
    have h := hp i
    rw [← p.cast_expect] at h
    exact_mod_cast h
  have hlo : Δ ≤ checkedCut a ⊆ᴮ checkedCut (p.expect (L i)) := by
    rw [checkedCut_subset_checked,if_pos hA]
    exact le_top
  exact bSet.subset_trans' hlo (checked_below_finiteWeightedCut p (C i) (L i) (hLow i))

#print axioms namedFiniteMinimax_mixedPolicy

end A4CH
