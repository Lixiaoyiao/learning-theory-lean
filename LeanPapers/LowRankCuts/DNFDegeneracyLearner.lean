import LeanPapers.LowRankCuts.DNFDegeneracy
import LeanPapers.LowRankCuts.DNFBlockerPolynomial
import LeanPapers.LowRankCuts.WidthCutRank
import LeanPapers.LowRankCuts.SpectralSerialInput

/-! Walsh and exact cut-rank guarantees for the degeneracy subclass. -/

namespace LeanPapers.LowRankCuts

open scoped Classical BigOperators

noncomputable section

private theorem envelopeCoeff_total {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) :
    (∑ s : Cube I, envelopeCoeff S s) = 1 := by
  have hOne (s : Cube I) : walsh s (fun _ => true) = 1 := by
    unfold walsh
    exact Finset.prod_eq_one (fun i _ => by cases s i <;> simp [walshBit,bitValue])
  have h := envelope_expansion_eq_conjunction S (fun _ => true)
  simpa [hOne,indicator] using h

/-- The signed formula has Walsh ℓ1 mass at most one plus twice the number
of nonempty cliques. In particular, this mass is linear in the term count
for constant degeneracy. -/
theorem dnfSign_walshL1_of_degeneracy {I A : Type*} [Fintype I] [DecidableEq I]
    (terms : A → Conjunction I) (U : Finset A) {d : ℕ}
    (hDeg : DegeneracyAtMost (compatibilityGraph terms) d) :
    walshL1 (dnfSign U (fun t => (terms t).holds)) ≤ 1+2*(U.card:ℝ)*(2:ℝ)^d := by
  let C := nonemptyCliques (compatibilityGraph terms) U
  let p (T : Finset A) := -((-1 : ℝ)^T.card)
  have he (x : Cube I) : dnfSign U (fun t => (terms t).holds) x =
      2*(∑ T ∈ C, p T * indicator (jointHolds terms T) x)-indicator (jointHolds terms ∅) x := by
    rw [dnfSign_clique_expansion]
    have h : jointHolds terms (∅ : Finset A) x := fun _ hi => (Finset.notMem_empty _ hi).elim
    rw [indicator,if_pos h]
  have hCoeff (s : Cube I) : walshCoeff (dnfSign U (fun t => (terms t).holds)) s =
      2*(∑ T ∈ C, p T * walshCoeff (indicator (jointHolds terms T)) s)-
        walshCoeff (indicator (jointHolds terms ∅)) s := by
    unfold walshCoeff correlation
    simp_rw [he,sub_mul,mul_assoc,Finset.sum_mul,average_sub,average_const_mul,average_finset_sum]
    simp_rw [mul_assoc,average_const_mul]
  have hBound (s : Cube I) : |walshCoeff (dnfSign U (fun t => (terms t).holds)) s| ≤
      2*(∑ T ∈ C, envelopeCoeff (clusterUnion terms T) s)+envelopeCoeff (clusterUnion terms ∅) s := by
    rw [hCoeff]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply add_le_add _ (joint_coeff_le_envelope terms ∅ s)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ => ?_)
    rw [abs_mul,show |p T| = 1 by simp [p,abs_pow],one_mul]
    exact joint_coeff_le_envelope terms T s
  unfold walshL1
  calc
    _ ≤ ∑ s : Cube I, (2*(∑ T ∈ C, envelopeCoeff (clusterUnion terms T) s)+
        envelopeCoeff (clusterUnion terms ∅) s) := Finset.sum_le_sum (fun s _ => hBound s)
    _ = 2*(C.card:ℝ)+1 := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm]
      simp_rw [envelopeCoeff_total]
      simp
    _ ≤ _ := by
      have hc : (C.card:ℝ) ≤ (U.card:ℝ)*(2:ℝ)^d := by
        exact_mod_cast nonemptyCliques_card_le hDeg U
      linarith

private theorem cutRank_dnfSign_cliques {I A X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ⊕ Y ≃ I) (terms : A → Conjunction I) (U : Finset A) :
    cutRank (unfoldCut e (dnfSign U (fun t => (terms t).holds))) ≤
      1+(nonemptyCliques (compatibilityGraph terms) U).card := by
  let C := nonemptyCliques (compatibilityGraph terms) U
  let onL (T : Finset A) (x : Cube X) := ∀ t ∈ T, ∀ i : X,
    e (.inl i) ∈ (terms t).support → x i = (terms t).value (e (.inl i))
  let onR (T : Finset A) (y : Cube Y) := ∀ t ∈ T, ∀ i : Y,
    e (.inr i) ∈ (terms t).support → y i = (terms t).value (e (.inr i))
  let p (T : Finset A) := -((-1 : ℝ)^T.card)
  let L (o : Option C) (x : Cube X) : ℝ := o.elim (-1) (fun T => 2*p T.val*indicator (onL T.val) x)
  let R (o : Option C) (y : Cube Y) : ℝ := o.elim 1 (fun T => indicator (onR T.val) y)
  have hSplit (T : Finset A) (x : Cube X) (y : Cube Y) :
      jointHolds terms T (joinCube e x y) ↔ onL T x ∧ onR T y := by
    constructor
    · intro h
      exact ⟨fun t ht i hi => by simpa [joinCube] using h t ht (e (.inl i)) hi,
        fun t ht i hi => by simpa [joinCube] using h t ht (e (.inr i)) hi⟩
    · rintro ⟨hL,hR⟩ t ht i hi
      have he := e.apply_symm_apply i
      cases hEq : e.symm i with
      | inl j =>
        rw [hEq] at he
        subst i
        simpa [joinCube] using hL t ht j hi
      | inr j =>
        rw [hEq] at he
        subst i
        simpa [joinCube] using hR t ht j hi
  have h (x : Cube X) (y : Cube Y) :
      unfoldCut e (dnfSign U (fun t => (terms t).holds)) x y = ∑ o, L o x*R o y := by
    rw [unfoldCut,dnfSign_clique_expansion,Fintype.sum_option]
    change 2*(∑ T ∈ C, p T * indicator (jointHolds terms T) (joinCube e x y))-1 =
      (-1)*1 + ∑ T : C, (2*p T.val*indicator (onL T.val) x)*indicator (onR T.val) y
    rw [Finset.mul_sum,← Finset.sum_attach C]
    have hPoint (T : C) : indicator (jointHolds terms T.val) (joinCube e x y) =
        indicator (onL T.val) x*indicator (onR T.val) y :=
      indicator_of_iff_and (hSplit T.val x y)
    simp_rw [hPoint]
    simp only [mul_assoc,Finset.attach_eq_univ]
    ring
  have hRank := rank_le_index (unfoldCut e (dnfSign U (fun t => (terms t).holds))) L R h
  simpa only [cutRank,Fintype.card_option,Fintype.card_coe,Nat.add_comm] using hRank

def degenerateDNFClass (n s d : ℕ) : Set (Cube (Fin n) → ℝ) :=
  {c | ∃ m ≤ s, ∃ terms : Fin m → Conjunction (Fin n),
    DegeneracyAtMost (compatibilityGraph terms) d ∧ c = dnfSign Finset.univ (fun t => (terms t).holds)}

theorem degenerateDNFClass_hasLowRankCuts {n s d : ℕ} {c : Cube (Fin n) → ℝ}
    (hc : c ∈ degenerateDNFClass n s d) (order : Equiv.Perm (Fin n)) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    IsSigned c ∧ HasLowRankCuts order c (1+s*2^d) ζ := by
  rcases hc with ⟨m,hm,terms,hD,rfl⟩
  refine ⟨fun x => by unfold dnfSign; split_ifs <;> simp,fun j _ hj => ?_⟩
  let e := prefixLayout hj.le order
  let M := unfoldCut e (dnfSign Finset.univ (fun t => (terms t).holds))
  have hC : (nonemptyCliques (compatibilityGraph terms) Finset.univ).card ≤ s*2^d := by
    have h := nonemptyCliques_card_le hD Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at h
    exact h.trans (Nat.mul_le_mul_right _ hm)
  refine ⟨M,(cutRank_dnfSign_cliques e terms Finset.univ).trans (Nat.add_le_add_left hC 1),?_⟩
  change cutL2 (M-M) ≤ ζ
  rw [sub_self]
  simpa [cutL2,l2Norm,l2Sq,average] using hζ

/-- Exact low rank gives a member-query learner for the degeneracy subclass
with the actual serial training and independent evaluation guarantees. -/
theorem exists_degenerateDNF_learner {n s d : ℕ} {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1/2)
    (order : Equiv.Perm (Fin (n+1))) (f : Cube (Fin (n+1)) → Bool) :
    let R := 1+s*2^d
    let labels := rationalBit ∘ f
    let L := inverseAccuracy ε
    let den := rationalInputDenBits ε
    ∃ e : RationalTrainingTape n R ε ≃ Cube (Fin (rationalTrainingTapeBitCount n R ε)),
      (2/3:ℝ) ≤ eventMass (fun bits =>
        let out := binarySpectralFromSerialTape(n,R,ε,order,f,e,bits)
        signedError (realCast labels) (realCast (fun x => (out.value x).value.interpret)) ≤
          sInf (signedError (realCast labels) '' degenerateDNFClass (n+1) s d) + (ε:ℝ) ∧
        out.gates ≤ polynomialSpectralSerialInputSteps n R L den ∧
        ∀ x, (out.value x).value.Valid ∧ (out.value x).gates ≤ polynomialSpectralBoostEvalGates n R L den) := by
  have hNE : (degenerateDNFClass (n+1) s d).Nonempty := by
    refine ⟨_,0,Nat.zero_le _,Fin.elim0,?_,rfl⟩
    rintro U ⟨i,_⟩
    exact Fin.elim0 i
  exact exists_binarySpectralFromFairSerialTape hε hε' order _ hNE f
    (fun _ hc => degenerateDNFClass_hasLowRankCuts hc order
      (div_nonneg (by exact_mod_cast hε.le) (by positivity)))

end

end LeanPapers.LowRankCuts
