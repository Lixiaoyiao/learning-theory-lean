import LeanPapers.LowRankCuts.IndependentMaskSupport
import LeanPapers.LowRankCuts.DNFFactorBudget
import LeanPapers.LowRankCuts.ClusterTruncation

/-! The clique-masking correlation estimate for the truncated DNF polynomial. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A cluster subset is independent when no two of its clusters share a variable. -/
def independentClusters (S : J → Finset I) (U : Finset J) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (S i) (S j)

def clusterCliqueKeep (regular : J → Prop) (adj : I → I → Prop)
    (i : J) (u : Cube I) : Prop := regular i → cliqueMode adj u

def independentCliqueLoss (S : J → Finset I) (ℓ : ℕ) (P : Cube I → ℝ)
    (a : J → Cube I → ℝ) (regular : J → Prop) (adj : I → I → Prop) (x : Cube I) : ℝ :=
  ∑ U ∈ Finset.univ.powerset.filter (fun U => U.card ≤ ℓ ∧ independentClusters S U),
    P x * ((∏ i ∈ U, -realWalshExpansion (a i) x) -
      ∏ i ∈ U, -realWalshExpansion (retainedRealModes (clusterCliqueKeep regular adj i) (a i)) x)

private theorem walshCoeff_sum {T : Type*} (F : Finset T) (g : T → Cube I → ℝ) (u : Cube I) :
    walshCoeff (fun x => ∑ i ∈ F, g i x) u = ∑ i ∈ F, walshCoeff (g i) u := by
  simp only [walshCoeff, correlation, Finset.sum_mul, average_finset_sum]

private theorem realWalshExpansion_neg (a : Cube I → ℝ) (x : Cube I) :
    realWalshExpansion (fun u => -a u) x = -realWalshExpansion a x := by
  simp only [realWalshExpansion, neg_mul, Finset.sum_neg_distrib]

omit [Fintype I] [DecidableEq I] in
private theorem retainedRealModes_neg (k : Cube I → Prop) (a : Cube I → ℝ) :
    retainedRealModes k (fun u => -a u) = fun u => -retainedRealModes k a u := by
  funext u
  by_cases h : k u <;> simp [retainedRealModes, h]

omit [Fintype J] [DecidableEq J] in
private theorem independentCliqueTerm_supported (S : J → Finset I) (U : Finset J)
    (hU : independentClusters S U) (P : Cube I → ℝ) (S₀ : Finset I)
    (hP : ∀ u, walshCoeff P u ≠ 0 → modeWithin S₀ u)
    (a : J → Cube I → ℝ) (ha : ∀ i u, a i u ≠ 0 → modeWithin (S i) u)
    (regular : J → Prop) (adj : I → I → Prop) (missed : Finset (I × I))
    (hshort : ∀ i, regular i → Disjoint (S i) S₀)
    (hmissed : ∀ i, regular i → ∀ p q, p ∈ S i → q ∈ S i → p ≠ q → ¬adj p q → (p,q) ∈ missed)
    (d₀ d : ℕ) (hPdeg : ∀ u, walshCoeff P u ≠ 0 → walshDegree u ≤ d₀)
    (hadeg : ∀ i ∈ U, ∀ u, a i u ≠ 0 → walshDegree u ≤ d)
    (u : Cube I) (hu : ¬(walshDegree u ≤ d₀ + U.card*d ∧ hasMissedPair missed u)) :
    walshCoeff (fun x => P x * ((∏ i ∈ U, -realWalshExpansion (a i) x) -
      ∏ i ∈ U, -realWalshExpansion (retainedRealModes (clusterCliqueKeep regular adj i) (a i)) x)) u = 0 := by
  let coeff : Option ↥U → Cube I → ℝ :=
    fun i => i.elim (walshCoeff P) (fun j v => -a j.val v)
  let keep : Option ↥U → Cube I → Prop :=
    fun i => i.elim (fun _ => True) (fun j => clusterCliqueKeep regular adj j.val)
  let support : Option ↥U → Finset I := fun i => i.elim S₀ (fun j => S j.val)
  have hcoeff (i : Option ↥U) (v : Cube I) (hv : coeff i v ≠ 0) : modeWithin (support i) v := by
    cases i with
    | none => exact hP v hv
    | some i => exact ha i.val v (fun h => hv (by simp [coeff, h]))
  have hremove (i : Option ↥U) (v : Cube I) (hv : coeff i v ≠ 0) (hk : ¬keep i v) :
      ∃ p ∈ missed, v p.1 = true ∧ v p.2 = true ∧ ∀ j, j ≠ i → p.1 ∉ support j ∧ p.2 ∉ support j := by
    cases i with
    | none => exact False.elim (hk trivial)
    | some i =>
      change ¬(regular i.val → cliqueMode adj v) at hk
      rw [Classical.not_imp] at hk
      rcases hk with ⟨hi, hnc⟩
      unfold cliqueMode at hnc
      push Not at hnc
      obtain ⟨p, hp, q, hq, hne, hno⟩ := hnc
      have hpv : v p = true := (Finset.mem_filter.mp hp).2
      have hqv : v q = true := (Finset.mem_filter.mp hq).2
      have hmem := hcoeff (.some i) v hv
      have hpS : p ∈ S i.val := hmem p hpv
      have hqS : q ∈ S i.val := hmem q hqv
      refine ⟨(p,q), hmissed i.val hi p q hpS hqS hne hno, hpv, hqv, ?_⟩
      intro j hj
      cases j with
      | none =>
        exact ⟨fun h => Finset.disjoint_left.mp (hshort i.val hi) hpS h,
          fun h => Finset.disjoint_left.mp (hshort i.val hi) hqS h⟩
      | some j =>
        have hji : i.val ≠ j.val := fun h => hj (congrArg some (Subtype.ext h.symm))
        have hdis := Finset.disjoint_left.mp (hU i.val i.property j.val j.property hji)
        exact ⟨fun h => hdis hpS h, fun h => hdis hqS h⟩
  have hdeg (v : Option ↥U → Cube I) (hv : ∀ i, coeff i (v i) ≠ 0) :
      (∑ i, walshDegree (v i)) ≤ d₀ + U.card*d := by
    rw [Fintype.sum_option]
    apply Nat.add_le_add (hPdeg _ (hv none))
    calc
      _ ≤ ∑ _j : ↥U, d := Finset.sum_le_sum (fun j _ => hadeg j.val j.property _ (fun h =>
        hv (some j) (by simp [coeff, h])))
      _ = _ := by simp
  have hdiff : realProductMaskDifference coeff keep = fun x =>
      P x * ((∏ i ∈ U, -realWalshExpansion (a i) x) -
      ∏ i ∈ U, -realWalshExpansion (retainedRealModes (clusterCliqueKeep regular adj i) (a i)) x) := by
    funext x
    unfold realProductMaskDifference
    rw [Fintype.prod_option, Fintype.prod_option]
    have hn : retainedRealModes (keep none) (walshCoeff P) = walshCoeff P := by
      funext v
      exact if_pos trivial
    have hP' : realWalshExpansion (walshCoeff P) x = P x := (walsh_inversion P x).symm
    simp only [show coeff none = walshCoeff P from rfl, hn, hP']
    rw [← mul_sub]
    congr 1
    have h₁ (i : ↥U) : realWalshExpansion (coeff (some i)) x = -realWalshExpansion (a i.val) x :=
      realWalshExpansion_neg _ _
    have h₂ (i : ↥U) : realWalshExpansion (retainedRealModes (keep (some i)) (coeff (some i))) x =
        -realWalshExpansion (retainedRealModes (clusterCliqueKeep regular adj i.val) (a i.val)) x := by
      change realWalshExpansion
        (retainedRealModes (clusterCliqueKeep regular adj i.val) (fun v => -a i.val v)) x = _
      rw [retainedRealModes_neg, realWalshExpansion_neg]
    simp only [h₁, h₂]
    rw [Finset.univ_eq_attach]
    exact congrArg₂ (· - ·)
      (Finset.prod_attach U (fun i => -realWalshExpansion (a i) x))
      (Finset.prod_attach U (fun i =>
        -realWalshExpansion (retainedRealModes (clusterCliqueKeep regular adj i) (a i)) x))
  rw [← hdiff]
  exact productMaskDifference_supported coeff keep support missed (d₀+U.card*d) hcoeff hremove hdeg u hu

omit [DecidableEq J] in
/-- The actual independent part of the short-and-cluster polynomial loses
Fourier mass only on modes containing a missed native pair. -/
theorem independentCliqueLoss_supported (S : J → Finset I) (ℓ : ℕ)
    (P : Cube I → ℝ) (S₀ : Finset I) (hP : ∀ u, walshCoeff P u ≠ 0 → modeWithin S₀ u)
    (a : J → Cube I → ℝ) (ha : ∀ i u, a i u ≠ 0 → modeWithin (S i) u)
    (regular : J → Prop) (adj : I → I → Prop) (missed : Finset (I × I))
    (hshort : ∀ i, regular i → Disjoint (S i) S₀)
    (hmissed : ∀ i, regular i → ∀ p q, p ∈ S i → q ∈ S i → p ≠ q → ¬adj p q → (p,q) ∈ missed)
    (d₀ d : ℕ) (hPdeg : ∀ u, walshCoeff P u ≠ 0 → walshDegree u ≤ d₀)
    (hadeg : ∀ i u, a i u ≠ 0 → walshDegree u ≤ d)
    (u : Cube I) (hu : ¬(walshDegree u ≤ d₀+ℓ*d ∧ hasMissedPair missed u)) :
    walshCoeff (independentCliqueLoss S ℓ P a regular adj) u = 0 := by
  unfold independentCliqueLoss
  rw [walshCoeff_sum]
  apply Finset.sum_eq_zero
  intro U hU
  obtain ⟨hcard, hind⟩ := (Finset.mem_filter.mp hU).2
  refine independentCliqueTerm_supported S U hind P S₀ hP a ha regular adj missed hshort hmissed
    d₀ d hPdeg (fun i _ => hadeg i) u ?_
  exact fun h => hu ⟨h.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d hcard) d₀), h.2⟩

end
end LeanPapers.LowRankCuts
