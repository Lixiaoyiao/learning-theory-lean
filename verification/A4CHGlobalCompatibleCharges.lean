import A4CHScoreCutWitnesses

/-! Global coherent charges from actual finite-prior Bayes bounds.
Each finite test system names only finitely many accuracy targets.
A finite policy on those targets extends to every named target, including
targets absent from the finite support. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {T : Type}

theorem NamedLookupsOn.restrict {Γ Δ : B} {Z g : bSet B} {t : T → bSet B}
    (h : NamedLookupsOn Γ Z g t) (hΔ : Δ ≤ Γ) : NamedLookupsOn Δ Z g t := by
  intro z
  obtain ⟨y,hy⟩ := h z
  exact ⟨y,fun i => (inf_le_inf_right _ hΔ).trans (hy i)⟩

theorem NamedLookupsOn.subfamily {Γ : B} {Z g : bSet B} {t : T → bSet B}
    {I : Type} (h : NamedLookupsOn Γ Z g t) (f : I → T) : NamedLookupsOn Γ Z g (t ∘ f) := by
  intro z
  obtain ⟨y,hy⟩ := h z
  exact ⟨y ∘ f,fun i => hy (f i)⟩

private def scoreWitnessCover (Γ : B) (Z σ obs lab : bSet B) (t : T → bSet B)
    (μ : bSet B → bSet B) (a : ℚ) (H : Finset T) : B :=
  ⨆ G : B, ⨆ ν : T → bSet B → bSet B,
    if G ≤ Γ ∧ ScoreChargeWitness G Z σ obs lab t μ a H ν then G else ⊥

set_option maxHeartbeats 1300000 in
private theorem supportedScoreWitness_cover {I : Type} [Fintype I] [Nonempty I]
    {Γ : B} {Z σ obs lab : bSet B} {μ : bSet B → bSet B}
    (law : NamedFiniteCutLaw Γ Z σ μ) (t : T → bSet B) (J : Finset T) (support : I → T)
    (hSupport : ∀ i ∈ J, ∃ j, support j = i)
    (ho : Γ ≤ bSet.is_func obs) (hl : Γ ≤ bSet.is_func lab)
    (hO : NamedLookupsOn Γ Z obs t) (hL : NamedLookupsOn Γ Z lab t)
    (hObs : ∀ i j, Γ ≤ graphAgreementEvent Z obs (t i) (t j) ∈ᴮ σ)
    (hLab : ∀ i j, Γ ≤ graphAgreementEvent Z lab (t i) (t j) ∈ᴮ σ)
    {a c : ℚ} (hac : a < c)
    (hPrior : ∀ π : RationalPrior I,
      Γ ≤ checkedCut c ⊆ᴮ namedFinitePriorBayesExpectation Z obs lab (fun i => t (support i)) μ π) :
    Γ ≤ scoreWitnessCover Γ Z σ obs lab t μ a J := by
  let tJ (i : I) := t (support i)
  let E (h : T) (p : PatternPolicy I) := namedPolicySuccess Z obs lab tJ p (t h)
  have hE (h : T) (p : PatternPolicy I) : Γ ≤ E h p ∈ᴮ σ :=
    namedPolicySuccess_sigma tJ p (t h) law.sigma (fun i j => hObs (support i) (support j))
      (fun i j => hLab (support i) (support j)) (fun i => hObs h (support i)) (fun i => hLab h (support i))
  let eff (p : RationalPrior (PatternPolicy I)) : B := namedPolicyFloor Z obs lab tJ μ a p
  have hOJ : NamedLookupsOn Γ Z obs tJ := hO.subfamily support
  have hLJ : NamedLookupsOn Γ Z lab tJ := hL.subfamily support
  have hObsJ (i j : I) : Γ ≤ graphAgreementEvent Z obs (tJ i) (tJ j) ∈ᴮ σ :=
    hObs (support i) (support j)
  have hLabJ (i j : I) : Γ ≤ graphAgreementEvent Z lab (tJ i) (tJ j) ∈ᴮ σ :=
    hLab (support i) (support j)
  have hCover : Γ ≤ ⨆ p : RationalPrior (PatternPolicy I), eff p :=
    namedFinitePrior_policyFloorCover law tJ ho hl hOJ hLJ hObsJ hLabJ hac hPrior
  refine (le_inf le_rfl hCover).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro p
  let Δ := Γ ⊓ eff p
  let ν (h : T) : bSet B → bSet B := namedMixtureCharge p μ (E h)
  have hΔ : Δ ≤ Γ := inf_le_left
  have hνLaw (h : T) : NamedFiniteCutLaw Δ Z σ (ν h) :=
    namedMixtureCharge_finiteLaw law p (E h) hΔ (fun q => hΔ.trans (hE h q))
  have hν : ScoreChargeWitness Δ Z σ obs lab t μ a J ν := by
    refine ⟨hνLaw,?_,?_,?_,?_⟩
    · intro h U
      exact namedMixtureCharge_dominated law p (E h) U (inf_le_left.trans hΔ)
        (fun q => inf_le_left.trans (hΔ.trans (hE h q))) inf_le_right
    · intro h k U
      exact namedPolicyCharge_agrees law p tJ U (t h) (t k) (inf_le_left.trans hΔ)
        (inf_le_left.trans (hΔ.trans ho)) (inf_le_left.trans (hΔ.trans hl)) inf_le_right
    · intro h k U
      let D := Δ ⊓ ((U ∈ᴮ σ) ⊓ namedAgreementOn obs lab U (t h) (t k) true)
      have hD : D ≤ Γ := inf_le_left.trans hΔ
      exact namedPolicyCharge_pair_budget law p tJ U (t h) (t k) hD
        (inf_le_right.trans inf_le_left) (hD.trans ho) (hD.trans hl)
        (hOJ.restrict hD) (hLJ.restrict hD)
        (fun q => hD.trans (hE h q)) (fun q => hD.trans (hE k q)) (inf_le_right.trans inf_le_right)
    · intro i hi
      obtain ⟨j,heq⟩ := hSupport i hi
      have h0 : Δ ≤ checkedCut a ⊆ᴮ finiteWeightedCut p.mass (fun q => μ (E i q)) := by
        rw [← heq]
        have he : Δ ≤ namedPolicyFloor Z obs lab tJ μ a p := inf_le_right
        exact he.trans (iInf_le (fun j : I =>
          checkedCut a ⊆ᴮ finiteWeightedCut p.mass (fun q => μ (E (support j) q))) j)
      have he := namedMixtureCharge_total law p (E i) hΔ (fun q => hΔ.trans (hE i q))
      exact bSet.bv_rw'' (bSet.bv_symm he) h0 bSet.B_ext_subset_right
  unfold scoreWitnessCover
  apply le_iSup_of_le Δ
  apply le_iSup_of_le ν
  rw [if_pos ⟨hΔ,hν⟩]


set_option maxHeartbeats 1100000 in
/-- Given a strict common lower bound on the named Bayes expectations of
all supported finite rational priors, produce globally compatible
dominated score charges with every target earning the lower accuracy. -/
theorem exists_compatible_score_family_of_namedBayes [Nonempty T]
    {Γ : B} {Z σ obs lab : bSet B} {μ : bSet B → bSet B}
    (law : NamedFiniteCutLaw Γ Z σ μ) (t : T → bSet B)
    (ho : Γ ≤ bSet.is_func obs) (hl : Γ ≤ bSet.is_func lab)
    (hO : NamedLookupsOn Γ Z obs t) (hL : NamedLookupsOn Γ Z lab t)
    (hObs : ∀ i j, Γ ≤ graphAgreementEvent Z obs (t i) (t j) ∈ᴮ σ)
    (hLab : ∀ i j, Γ ≤ graphAgreementEvent Z lab (t i) (t j) ∈ᴮ σ)
    {a c : ℚ} (ha : 0 ≤ a ∧ a ≤ 1) (hac : a < c)
    (hPrior : ∀ (n : ℕ) (f : Fin (n+1) → T) (π : RationalPrior (Fin (n+1))),
      Γ ≤ checkedCut c ⊆ᴮ namedFinitePriorBayesExpectation Z obs lab (fun i => t (f i)) μ π) :
    ∃ ν : T → ScoreEvent Γ σ → bSet B, CompatibleScoreFamily (Z := Z) obs lab t μ a ν := by
  let I := ScoreCoordinate T (ScoreEvent Γ σ)
  let P := ScorePinnedCoordinate T (ScoreEvent Γ σ)
  let spec : GuardedCutSpec I P B := scoreCutSpec (Z := Z) obs lab t μ a
  have hFixed (j : P) : Γ ⊓ spec.fixedAt j ≤ spec.fixedValue j ∈ᴮ roundedCutCarrier B := by
    cases j with
    | law U =>
      exact (le_inf inf_le_left (inf_le_left.trans U.property)).trans (law.typed _)
    | zero i U => exact le_top.trans (checkedCut_typed 0)
    | threshold => exact le_top.trans (checkedCut_typed a)
  have hFinite (F : Finset (GuardedCutTest I P)) :
      Γ ≤ ⨆ w : (I × ℚ) → B, ⨅ q : F, (q.val.constraint spec).value w := by
    let d := Classical.choice ‹Nonempty T›
    let chooseTarget (q : GuardedCutTest I P) := (scoreTestTarget q).getD d
    let J : Finset T := insert d (F.image chooseTarget)
    have hJ : 0 < J.card := Finset.card_pos.mpr ⟨d,Finset.mem_insert_self ..⟩
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
    let e : Fin (n+1) ≃ ↥J := (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans hn)).symm
    let support (i : Fin (n+1)) := (e i).val
    have hs (i : T) (hi : i ∈ J) : ∃ j : Fin (n+1), support j = i :=
      ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply (⟨i,hi⟩ : ↥J))⟩
    have hCover : Γ ≤ scoreWitnessCover Γ Z σ obs lab t μ a J :=
      supportedScoreWitness_cover law t J support hs ho hl hO hL hObs hLab hac (hPrior n support)
    unfold scoreWitnessCover at hCover
    refine hCover.trans (iSup_le fun G => iSup_le fun ν => ?_)
    by_cases h : G ≤ Γ ∧ ScoreChargeWitness G Z σ obs lab t μ a J ν
    · rw [if_pos h]
      apply le_iSup_of_le (actualCutBits (chargeWitnessCoordinate ν μ a))
      apply le_iInf
      intro q
      apply scoreWitness_satisfies h.1 law ha h.2 q.val
      intro i hi
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q.val,q.property,by simp only [chooseTarget,hi,Option.getD_some]⟩)
    · rw [if_neg h]
      exact bot_le
  obtain ⟨C,hC⟩ := exists_guarded_cut_solution spec Γ hFixed hFinite
  exact ⟨fun i U => C (.charge i U),compatibleScoreFamily_of_guarded t μ a C hC⟩

#print axioms exists_compatible_score_family_of_namedBayes

end A4CH
