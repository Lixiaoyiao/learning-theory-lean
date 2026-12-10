import A4CHNamedBayesEnvelope

/-! Exact iid tensorization of finite Bayes coefficients on equality
patterns realized by arbitrary named observation and label graphs. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.FinitePrior Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

private theorem pointExperiment_accuracy_point {Θ A Y : Type} [Fintype A] [Fintype Y]
    (obs : Θ → A) (lab : Θ → Y) (f : A → Y) (i : Θ) :
    accuracy (pointExperiment obs lab) (fun a => Law.point (f a)) i =
      if f (obs i) = lab i then 1 else 0 := by
  change (Law.point (obs i,lab i)).expect (fun oy => (Law.point (f oy.1)).mass oy.2) = _
  rw [Law.expect_point]
  change (Law.point (f (obs i))).mass (lab i) = _
  simp [Law.point,eq_comm]

private theorem bayesAccuracy_le_of_equality_patterns {Θ A C Y V : Type}
    [Fintype Θ] [Fintype A] [Fintype C] [Fintype Y] [Fintype V] [Nonempty Y] [Nonempty V]
    (π : Law Θ) (a : Θ → A) (c : Θ → C) (y : Θ → Y) (v : Θ → V)
    (hc : ∀ i j, c i = c j → a i = a j)
    (hv : ∀ i j, y i = y j → v i = v j) :
    bayesAccuracy (pointExperiment a y) π ≤ bayesAccuracy (pointExperiment c v) π := by
  let E := pointExperiment a y
  let F := pointExperiment c v
  let f := bayesLabel E π
  let g (b : C) : V := if h : ∃ i, c i = b ∧ f (a i) = y i then v h.choose
    else Classical.choice ‹Nonempty V›
  rw [← average_accuracy_bayes_rule E π]
  refine (π.expect_mono (g := accuracy F (fun b => Law.point (g b))) (fun i => ?_)).trans
    (average_accuracy_le_bayes F π _)
  change accuracy (pointExperiment a y) (fun a => Law.point (f a)) i ≤ accuracy (pointExperiment c v) (fun b => Law.point (g b)) i
  rw [pointExperiment_accuracy_point,pointExperiment_accuracy_point]
  by_cases hi : f (a i) = y i
  · have h : ∃ j, c j = c i ∧ f (a j) = y j := ⟨i,rfl,hi⟩
    have hObs := hc h.choose i h.choose_spec.1
    have hLab : y h.choose = y i :=
      h.choose_spec.2.symm.trans (hObs ▸ hi)
    have hEq : g (c i) = v i := by
      unfold g
      rw [dif_pos h]
      exact hv _ _ hLab
    rw [if_pos hi,if_pos hEq]
  · rw [if_neg hi]
    split_ifs <;> norm_num

/-- Recoding finite target observations and labels without changing
their equality patterns preserves the exact Bayes value. -/
theorem bayesAccuracy_of_equality_patterns {Θ A C Y V : Type}
    [Fintype Θ] [Fintype A] [Fintype C] [Fintype Y] [Fintype V] [Nonempty Y] [Nonempty V]
    (π : Law Θ) (a : Θ → A) (c : Θ → C) (y : Θ → Y) (v : Θ → V)
    (hc : ∀ i j, c i = c j ↔ a i = a j)
    (hv : ∀ i j, v i = v j ↔ y i = y j) :
    bayesAccuracy (pointExperiment a y) π = bayesAccuracy (pointExperiment c v) π :=
  le_antisymm (bayesAccuracy_le_of_equality_patterns π _ _ _ _ (fun i j => (hc i j).mp) (fun i j => (hv i j).mpr))
    (bayesAccuracy_le_of_equality_patterns π _ _ _ _ (fun i j => (hc i j).mpr) (fun i j => (hv i j).mp))

def BayesPattern.Valid {Θ : Type} (p : BayesPattern Θ) : Prop :=
  (∀ i j, p.1 i j = true ↔ p.1 i = p.1 j) ∧ (∀ i j, p.2 i j = true ↔ p.2 i = p.2 j)

private theorem rowPattern_valid_of_named_equality {Θ B : Type} [NontrivialCompleteBooleanAlgebra B]
    {Γ : B} (hΓ : Γ ≠ ⊥) (p : Θ → Θ → Bool) (a : Θ → bSet B)
    (h : ∀ i j, Γ ≤ if p i j then (a i =ᴮ a j) else (a i =ᴮ a j)ᶜ) :
    ∀ i j, p i j = true ↔ p i = p j := by
  have forward (i j : Θ) (hij : p i j = true) : Γ ≤ a i =ᴮ a j := by simpa only [hij,if_true] using h i j
  have reverse (i j : Θ) (hij : Γ ≤ a i =ᴮ a j) : p i j = true := by
    cases e : p i j
    · have hNe : Γ ≤ (a i =ᴮ a j)ᶜ := by simpa only [e,Bool.false_eq_true,if_false] using h i j
      exact (hΓ (le_bot_iff.mp ((le_inf hij hNe).trans inf_compl_eq_bot.le))).elim
    · rfl
  intro i j
  constructor
  · intro hij
    have e := forward i j hij
    funext k
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => reverse j k (bSet.bv_trans (bSet.bv_symm e) (forward i k h)),
      fun h => reverse i k (bSet.bv_trans e (forward j k h))⟩
  · intro hEq
    exact (congrFun hEq j).trans (reverse j j bSet.bv_refl)

theorem namedBayesPattern_valid {Θ B : Type} [NontrivialCompleteBooleanAlgebra B]
    {Γ : B} (hΓ : Γ ≠ ⊥) (Z obs lab : bSet B) (target : Θ → bSet B) (p : BayesPattern Θ)
    (z : bSet B) (a y : Θ → bSet B)
    (hPat : Γ ≤ z ∈ᴮ namedBayesPattern Z obs lab target p)
    (ho : Γ ≤ bSet.is_func obs) (hl : Γ ≤ bSet.is_func lab)
    (hO : ∀ i, Γ ≤ bSet.pair (bSet.pair (target i) z) (a i) ∈ᴮ obs)
    (hL : ∀ i, Γ ≤ bSet.pair (bSet.pair (target i) z) (y i) ∈ᴮ lab) :
    p.Valid := by
  obtain ⟨hA,hY⟩ := namedBayesPattern_lookup_bits Z obs lab target p z a y hPat ho hl hO hL
  exact ⟨rowPattern_valid_of_named_equality hΓ p.1 a hA,rowPattern_valid_of_named_equality hΓ p.2 y hY⟩

variable {Θ : Type} [Fintype Θ]

def iidBayesPattern (r : ℕ) (p : Fin r → BayesPattern Θ) : BayesPattern (Fin r → Θ) :=
  (fun θ θ' => decide (∀ i, (p i).1 (θ i) (θ' i) = true),
   fun θ θ' => decide (∀ i, (p i).2 (θ i) (θ' i) = true))

def RationalPrior.iid (π : RationalPrior Θ) (r : ℕ) : RationalPrior (Fin r → Θ) where
  mass θ := ∏ i, π.mass (θ i)
  nonneg θ := Finset.prod_nonneg (fun _ _ => π.nonneg _)
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin r) θ => π.mass θ)]
    simp only [π.total,Finset.prod_const_one]

theorem RationalPrior.iid_law (π : RationalPrior Θ) (r : ℕ) :
    (π.iid r).law = Law.pi (fun _ : Fin r => π.law) := by
  ext a
  change ((∏ i, π.mass (a i) : ℚ):ℝ) = ∏ i, (π.mass (a i):ℝ)
  push_cast
  rfl

omit [Fintype Θ] in
private theorem iidRow_eq_iff (r : ℕ) (f : Fin r → Θ → Θ → Bool)
    (h : ∀ i j k, f i j k = true ↔ f i j = f i k) (a b : Fin r → Θ) :
    (fun c : Fin r → Θ => decide (∀ i, f i (a i) (c i) = true)) =
      (fun c : Fin r → Θ => decide (∀ i, f i (b i) (c i) = true)) ↔
      (fun i => f i (a i)) = (fun i => f i (b i)) := by
  constructor
  · intro he
    have hh : (decide (∀ i, f i (a i) (b i) = true)) = true :=
      (congrFun he b).trans (decide_eq_true (fun i => (h i _ _).mpr rfl))
    exact funext fun i => (h i _ _).mp ((of_decide_eq_true hh) i)
  · intro he
    funext c
    have hh (i : Fin r) : f i (a i) (c i) = f i (b i) (c i) := congrFun (congrFun he i) (c i)
    simp_rw [hh]

set_option maxHeartbeats 740000 in
/-- The exact iid tensor product of the coefficients on realized named
equality patterns. No atomicity assumption enters the native coefficients. -/
theorem bayesAccuracy_iidPatterns (r : ℕ) (π : Law Θ) (p : Fin r → BayesPattern Θ)
    (h : ∀ i, (p i).Valid) :
    bayesAccuracy (pointExperiment (iidBayesPattern r p).1 (iidBayesPattern r p).2) (Law.pi (fun _ : Fin r => π)) =
      ∏ i, bayesAccuracy (pointExperiment (p i).1 (p i).2) π := by
  let P : Law (Fin r → Θ) := Law.pi (fun _ : Fin r => π)
  let a (θ : Fin r → Θ) (i : Fin r) := (p i).1 (θ i)
  let y (θ : Fin r → Θ) (i : Fin r) := (p i).2 (θ i)
  have hObs (i j : Fin r → Θ) : a i = a j ↔ (iidBayesPattern r p).1 i = (iidBayesPattern r p).1 j :=
    (iidRow_eq_iff r (fun i => (p i).1) (fun i => (h i).1) i j).symm
  have hLab (i j : Fin r → Θ) : y i = y j ↔ (iidBayesPattern r p).2 i = (iidBayesPattern r p).2 j :=
    (iidRow_eq_iff r (fun i => (p i).2) (fun i => (h i).2) i j).symm
  have hRecode : bayesAccuracy (pointExperiment (iidBayesPattern r p).1 (iidBayesPattern r p).2) P =
      bayesAccuracy (pointExperiment a y) P :=
    bayesAccuracy_of_equality_patterns P (iidBayesPattern r p).1 a (iidBayesPattern r p).2 y hObs hLab
  have hTensor : bayesAccuracy (pointExperiment a y) P =
      ∏ i, bayesAccuracy (pointExperiment (p i).1 (p i).2) π := by
    unfold a y P
    rw [pointExperiment_product,bayesAccuracy_product]
  exact hRecode.trans hTensor

#print axioms namedBayesPattern_valid
#print axioms bayesAccuracy_iidPatterns

end A4CH
