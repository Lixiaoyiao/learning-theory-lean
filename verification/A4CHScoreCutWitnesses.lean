import A4CHCompatibleCutFamily

/-! Checking a finite charge constraint needs the accuracy guarantee
only on the targets that occur in total-mass tests. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {T : Type}

structure ScoreChargeWitness (G : B) (Z σ obs lab : bSet B) (t : T → bSet B)
    (μ : bSet B → bSet B) (a : ℚ) (H : Finset T) (ν : T → bSet B → bSet B) : Prop where
  law : ∀ i, NamedFiniteCutLaw G Z σ (ν i)
  dominated : ∀ i U, G ⊓ (U ∈ᴮ σ) ≤ ν i U ⊆ᴮ μ U
  agree : ∀ i j U, G ⊓ namedAgreementOn obs lab U (t i) (t j) false ≤ ν i U =ᴮ ν j U
  budget : ∀ i j U, G ⊓ ((U ∈ᴮ σ) ⊓ namedAgreementOn obs lab U (t i) (t j) true) ≤
    addCut (ν i U) (ν j U) ⊆ᴮ μ U
  total : ∀ i ∈ H, G ≤ checkedCut a ⊆ᴮ ν i Z

def chargeWitnessCoordinate {Γ : B} {σ : bSet B} (ν : T → bSet B → bSet B)
    (μ : bSet B → bSet B) (a : ℚ) : ScoreCoordinate T (ScoreEvent Γ σ) → bSet B
  | .charge i U => ν i U.val
  | .law U => μ U.val
  | .threshold => checkedCut a

private theorem chargeWitnessCoordinate_unit {Γ G : B} {Z σ obs lab : bSet B}
    {t : T → bSet B} {μ : bSet B → bSet B} {a : ℚ} {H : Finset T} {ν : T → bSet B → bSet B}
    (hG : G ≤ Γ) (hμ : NamedFiniteCutLaw Γ Z σ μ) (ha : 0 ≤ a ∧ a ≤ 1)
    (hν : ScoreChargeWitness G Z σ obs lab t μ a H ν)
    (i : ScoreCoordinate T (ScoreEvent Γ σ)) :
    (G ≤ chargeWitnessCoordinate ν μ a i ∈ᴮ roundedCutCarrier B) ∧
      (G ≤ checkedCut 0 ⊆ᴮ chargeWitnessCoordinate ν μ a i) ∧
      (G ≤ chargeWitnessCoordinate ν μ a i ⊆ᴮ checkedCut 1) := by
  cases i with
  | charge k U =>
    have h := le_inf le_rfl (hG.trans U.property)
    exact ⟨h.trans ((hν.law k).typed _),h.trans ((hν.law k).nonnegative _),h.trans ((hν.law k).bounded _)⟩
  | law U =>
    have h := le_inf hG (hG.trans U.property)
    exact ⟨h.trans (hμ.typed _),h.trans (hμ.nonnegative _),h.trans (hμ.bounded _)⟩
  | threshold =>
    have h0 : G ≤ (checkedCut 0 : bSet B) ⊆ᴮ checkedCut a := by
      rw [checkedCut_subset_checked,if_pos ha.1]
      exact le_top
    have h1 : G ≤ (checkedCut a : bSet B) ⊆ᴮ checkedCut 1 := by
      rw [checkedCut_subset_checked,if_pos ha.2]
      exact le_top
    exact ⟨le_top.trans (checkedCut_typed _),h0,h1⟩

private theorem subset_of_score_eq {G : B} {C D : bSet B} (h : G ≤ C =ᴮ D) : G ≤ C ⊆ᴮ D :=
  bSet.bv_rw'' h bSet.subset_self bSet.B_ext_subset_right

set_option maxHeartbeats 1400000 in
private theorem scoreWitness_compare {Γ G : B} {Z σ obs lab : bSet B}
    {t : T → bSet B} {μ : bSet B → bSet B} {a : ℚ} {H : Finset T} {ν : T → bSet B → bSet B}
    (hG : G ≤ Γ) (hμ : NamedFiniteCutLaw Γ Z σ μ)
    (hν : ScoreChargeWitness G Z σ obs lab t μ a H ν) (i j : ScoreCoordinate T (ScoreEvent Γ σ))
    (hMention : ∀ h, scoreTestTarget (.basic (.compare i j 0 trivial) :
      GuardedCutTest _ (ScorePinnedCoordinate T (ScoreEvent Γ σ))) = some h → h ∈ H) :
    G ⊓ (scoreCutSpec (Z := Z) obs lab t μ a).compareAt i j ≤
      chargeWitnessCoordinate ν μ a i ⊆ᴮ chargeWitnessCoordinate ν μ a j := by
  cases i <;> cases j
  all_goals try (simp only [scoreCutSpec,inf_bot_eq]; exact bot_le)
  · rename_i i U j V
    let D := G ⊓ ((U.val =ᴮ V.val) ⊓ (if i = j then ⊤ else namedAgreementOn obs lab U.val (t i) (t j) false))
    change D ≤ ν i U.val ⊆ᴮ ν j V.val
    have hDG : D ≤ G := inf_le_left
    have hu : D ≤ U.val =ᴮ V.val := inf_le_right.trans inf_le_left
    have hV := (le_inf hDG hu).trans ((hν.law j).congr U.val V.val)
    have he : D ≤ ν i U.val =ᴮ ν j U.val := by
      by_cases hij : i = j
      · subst j
        exact bSet.bv_refl
      · have hObs : D ≤ namedAgreementOn obs lab U.val (t i) (t j) false := by
          unfold D
          rw [if_neg hij]
          exact inf_le_right.trans inf_le_right
        exact (le_inf hDG hObs).trans (hν.agree i j U.val)
    exact subset_of_score_eq (bSet.bv_trans he hV)
  · rename_i i U V
    change G ⊓ (U.val =ᴮ V.val) ≤ ν i U.val ⊆ᴮ μ V.val
    have he : G ⊓ (U.val =ᴮ V.val) ≤ μ U.val =ᴮ μ V.val :=
      (le_inf (inf_le_left.trans hG) inf_le_right).trans (hμ.congr _ _)
    exact bSet.bv_rw'' he ((le_inf inf_le_left (inf_le_left.trans (hG.trans U.property))).trans
      (hν.dominated i U.val)) bSet.B_ext_subset_right
  · rename_i i U
    change G ⊓ (U.val =ᴮ Z) ≤ checkedCut a ⊆ᴮ ν i U.val
    have hi : i ∈ H := hMention i rfl
    have he : G ⊓ (U.val =ᴮ Z) ≤ ν i U.val =ᴮ ν i Z := (hν.law i).congr U.val Z
    exact bSet.bv_rw'' (bSet.bv_symm he) (inf_le_left.trans (hν.total i hi)) bSet.B_ext_subset_right

set_option maxHeartbeats 1400000 in
private theorem scoreWitness_add {Γ G : B} {Z σ obs lab : bSet B}
    {t : T → bSet B} {μ : bSet B → bSet B} {a : ℚ} {H : Finset T} {ν : T → bSet B → bSet B}
    (hG : G ≤ Γ) (hν : ScoreChargeWitness G Z σ obs lab t μ a H ν)
    (i j k : ScoreCoordinate T (ScoreEvent Γ σ)) :
    G ⊓ (scoreCutSpec (Z := Z) obs lab t μ a).addAt i j k ≤
      addCut (chargeWitnessCoordinate ν μ a i) (chargeWitnessCoordinate ν μ a j) =ᴮ chargeWitnessCoordinate ν μ a k := by
  cases i <;> cases j <;> cases k
  all_goals try (simp only [scoreCutSpec,inf_bot_eq]; exact bot_le)
  rename_i i U j V k W
  by_cases h : i = j ∧ i = k
  · rcases h with ⟨rfl,rfl⟩
    simp only [scoreCutSpec,and_self,if_true,chargeWitnessCoordinate]
    let D := G ⊓ (namedDisjointValue U.val V.val ⊓ (namedUnion₂ U.val V.val =ᴮ W.val))
    have hDG : D ≤ G := inf_le_left
    have hSum : D ≤ addCut (ν i U.val) (ν i V.val) =ᴮ ν i (namedUnion₂ U.val V.val) :=
      (le_inf (le_inf hDG (le_inf (hDG.trans (hG.trans U.property)) (hDG.trans (hG.trans V.property))))
        (inf_le_right.trans inf_le_left)).trans ((hν.law i).disjointAdd _ _)
    exact bSet.bv_trans hSum ((le_inf hDG (inf_le_right.trans inf_le_right)).trans ((hν.law i).congr _ _))
  · simp [scoreCutSpec,h]

set_option maxHeartbeats 1250000 in
private theorem scoreWitness_addBelow {Γ G : B} {Z σ obs lab : bSet B}
    {t : T → bSet B} {μ : bSet B → bSet B} {a : ℚ} {H : Finset T} {ν : T → bSet B → bSet B}
    (hG : G ≤ Γ) (hμ : NamedFiniteCutLaw Γ Z σ μ)
    (hν : ScoreChargeWitness G Z σ obs lab t μ a H ν)
    (i j k : ScoreCoordinate T (ScoreEvent Γ σ)) :
    G ⊓ (scoreCutSpec (Z := Z) obs lab t μ a).addBelowAt i j k ≤
      addCut (chargeWitnessCoordinate ν μ a i) (chargeWitnessCoordinate ν μ a j) ⊆ᴮ chargeWitnessCoordinate ν μ a k := by
  cases i <;> cases j <;> cases k
  all_goals try (simp only [scoreCutSpec,inf_bot_eq]; exact bot_le)
  rename_i i U j V W
  let D := G ⊓ (((U.val =ᴮ V.val) ⊓ (U.val =ᴮ W.val)) ⊓ namedAgreementOn obs lab U.val (t i) (t j) true)
  change D ≤ addCut (ν i U.val) (ν j V.val) ⊆ᴮ μ W.val
  have hDG : D ≤ G := inf_le_left
  have hV : D ≤ ν j U.val =ᴮ ν j V.val :=
    (le_inf hDG (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans ((hν.law j).congr _ _)
  have hW : D ≤ μ U.val =ᴮ μ W.val :=
    (le_inf (hDG.trans hG) (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans (hμ.congr _ _)
  have h0 : D ≤ addCut (ν i U.val) (ν j U.val) ⊆ᴮ μ U.val :=
    (le_inf hDG (le_inf (hDG.trans (hG.trans U.property)) (inf_le_right.trans inf_le_right))).trans
      (hν.budget i j U.val)
  exact bSet.bv_rw'' hW (bSet.bv_rw'' (addCut_congr bSet.bv_refl hV) h0 bSet.B_ext_subset_left)
    bSet.B_ext_subset_right

set_option maxHeartbeats 1250000 in
theorem scoreWitness_satisfies {Γ G : B} {Z σ obs lab : bSet B}
    {t : T → bSet B} {μ : bSet B → bSet B} {a : ℚ} {H : Finset T} {ν : T → bSet B → bSet B}
    (hG : G ≤ Γ) (hμ : NamedFiniteCutLaw Γ Z σ μ) (ha : 0 ≤ a ∧ a ≤ 1)
    (hν : ScoreChargeWitness G Z σ obs lab t μ a H ν)
    (q : GuardedCutTest (ScoreCoordinate T (ScoreEvent Γ σ)) (ScorePinnedCoordinate T (ScoreEvent Γ σ)))
    (hMention : ∀ i, scoreTestTarget q = some i → i ∈ H) :
    G ≤ (q.constraint (scoreCutSpec (Z := Z) obs lab t μ a)).value
      (actualCutBits (chargeWitnessCoordinate ν μ a)) := by
  let C : ScoreCoordinate T (ScoreEvent Γ σ) → bSet B := chargeWitnessCoordinate ν μ a
  have hu (i : ScoreCoordinate T (ScoreEvent Γ σ)) := chargeWitnessCoordinate_unit hG hμ ha hν i
  apply guardedCutTest_sound _ q C (fun i => (hu i).1)
  cases q with
  | basic v =>
    cases v with
    | low i _ _ => exact (hu i).2.1
    | high i _ _ => exact (hu i).2.2
    | mono _ _ _ _ => exact trivial
    | compare i j r pr =>
      exact scoreWitness_compare hG hμ hν i j (fun h hh => hMention h (by
        cases i <;> cases j <;> exact hh))
    | addLow i j k _ _ _ _ _ => exact scoreWitness_add hG hν i j k
    | addHigh i j k _ _ _ _ _ => exact scoreWitness_add hG hν i j k
  | sumBelow i j k _ _ _ _ => exact scoreWitness_addBelow hG hμ hν i j k
  | fixed j q =>
    cases j with
    | law _ => exact bSet.bv_refl
    | threshold => exact bSet.bv_refl
    | zero i U =>
      change G ⊓ (U.val =ᴮ (∅ : bSet B)) ≤ ν i U.val =ᴮ checkedCut 0
      exact bSet.bv_trans ((hν.law i).congr _ _) (inf_le_left.trans (hν.law i).empty)

#print axioms scoreWitness_satisfies

end A4CH
