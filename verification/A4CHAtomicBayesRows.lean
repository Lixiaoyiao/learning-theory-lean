import A4CHAtomicFibreSuccessBridge
import A4CHBayesPrefixGoodHigh

/-! Restrict actual high events and true label lookups to a single
training atom and observed training-label tuple. -/

open Lattice A4Borel A4SectionRisk
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem omegaOne_forall_of_checked {Γ : B} (Q : bSet B → B) (hQ : bSet.B_ext Q)
    (h : ∀ i : (omegaOne : bSet B).type, Γ ≤ Q ((omegaOne : bSet B).func i)) :
    Γ ≤ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹ Q j := by
  apply le_iInf
  intro j
  rw [← deduction,omegaOne_checkedIndex_cover,inf_iSup_eq']
  apply iSup_le
  intro i
  exact (le_inf (bSet.bv_symm inf_le_right) (inf_le_left.trans (h i))).trans (hQ _ _)

private theorem atomicObs_point_ext (d : ModelRiskCutNames B) (t s a : bSet B) :
    bSet.B_ext (fun x => atomicFibreObs d t s x a) :=
  bSet.B_ext_term (fun k => bSet.pair k a ∈ᴮ d.obsGraph) (fun x => bSet.pair t (bSet.pair s x))
    bSet.B_ext_pair_mem_left (fun h => bSet.pair_congr bSet.bv_refl (bSet.pair_congr bSet.bv_refl h))

def namedAtomicObservedRow (d : ModelRiskCutNames B) (t s a H : bSet B) : bSet B :=
  bSet.subset.mk (u := d.testing) (fun k =>
    (bSet.pair s (d.testing.func k) ∈ᴮ H) ⊓ atomicFibreObs d t s (d.testing.func k) a)

theorem namedAtomicObservedRow_mem (d : ModelRiskCutNames B) (t s a H x : bSet B) :
    (x ∈ᴮ namedAtomicObservedRow d t s a H) =
      (x ∈ᴮ d.testing) ⊓ ((bSet.pair s x ∈ᴮ H) ⊓ atomicFibreObs d t s x a) :=
  comprehension_mem_value d.testing (fun x => (bSet.pair s x ∈ᴮ H) ⊓ atomicFibreObs d t s x a)
    (bSet.B_ext_inf bSet.B_ext_pair_mem_right (atomicObs_point_ext d t s a)) x

def namedAtomicBayesHighGraph (d : ModelRiskCutNames B) (t H : OmegaScoreIndex B → bSet B)
    (s a : bSet B) : bSet B :=
  namedOmegaScoreTable (fun i => namedAtomicObservedRow d (t i) s a (H i))

theorem namedAtomicBayesHighGraph_lookup (d : ModelRiskCutNames B) (t H : OmegaScoreIndex B → bSet B)
    (s a x : bSet B) (i : OmegaScoreIndex B) :
    (bSet.pair ((omegaOne : bSet B).func i) x ∈ᴮ namedAtomicBayesHighGraph d t H s a) =
      (x ∈ᴮ d.testing) ⊓ ((bSet.pair s x ∈ᴮ H i) ⊓ atomicFibreObs d (t i) s x a) := by
  rw [namedAtomicBayesHighGraph,namedOmegaScoreTable_lookup,namedAtomicObservedRow_mem]

private def atomicFibreLabelValue (d : ModelRiskCutNames B) (t : OmegaScoreIndex B → bSet B) (s k y : bSet B) : B :=
  ⨆ i : OmegaScoreIndex B, ⨆ x : bSet B,
    (k =ᴮ bSet.pair ((omegaOne : bSet B).func i) x) ⊓ atomicFibreLabel d (t i) s x y

def namedAtomicFibreLabelGraph (d : ModelRiskCutNames B) (t : OmegaScoreIndex B → bSet B) (s : bSet B) : bSet B :=
  namedPairRelation (bSet.prod omegaOne d.testing) d.labelCarrier (atomicFibreLabelValue d t s)

private theorem atomicFibreLabelValue_lookup (d : ModelRiskCutNames B) (t : OmegaScoreIndex B → bSet B)
    (s x y : bSet B) (i : OmegaScoreIndex B) :
    atomicFibreLabelValue d t s (bSet.pair ((omegaOne : bSet B).func i) x) y = atomicFibreLabel d (t i) s x y := by
  unfold atomicFibreLabelValue
  apply le_antisymm
  · apply iSup_le
    intro j
    apply iSup_le
    intro u
    let Δ := ((bSet.pair ((omegaOne : bSet B).func i) x) =ᴮ bSet.pair ((omegaOne : bSet B).func j) u) ⊓
      atomicFibreLabel d (t j) s u y
    have he := bSet.pair_eq_pair_iff.mp (show Δ ≤ _ from inf_le_left)
    by_cases h : i = j
    · subst j
      exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl
        (bSet.pair_congr bSet.bv_refl (bSet.bv_symm he.2))) bSet.bv_refl) bSet.bv_refl inf_le_right
    · exact (he.1.trans_eq (omegaOne_checkedIndex_sep i j h)).trans bot_le
  · exact le_iSup_of_le i (le_iSup_of_le x (le_inf bSet.bv_refl le_rfl))

theorem namedAtomicFibreLabelGraph_lookup (d : ModelRiskCutNames B) (t : OmegaScoreIndex B → bSet B)
    (s x y : bSet B) (i : OmegaScoreIndex B) :
    (bSet.pair (bSet.pair ((omegaOne : bSet B).func i) x) y ∈ᴮ namedAtomicFibreLabelGraph d t s) =
      ((x ∈ᴮ d.testing) ⊓ (y ∈ᴮ d.labelCarrier)) ⊓ atomicFibreLabel d (t i) s x y := by
  unfold namedAtomicFibreLabelGraph
  have h1 (y : bSet B) : bSet.B_ext (fun k => atomicFibreLabelValue d t s k y) :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
      bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const))
  have h2 (k : bSet B) : bSet.B_ext (atomicFibreLabelValue d t s k) :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
      bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right))
  rw [namedPairRelation_mem _ _ (atomicFibreLabelValue d t s) h1 h2,atomicFibreLabelValue_lookup]
  have ht : (⊤ : B) ≤ ((omegaOne : bSet B).func i) ∈ᴮ omegaOne := by
    rw [omegaOne_checkedIndex_cover]
    exact le_iSup_of_le i bSet.bv_refl
  have he : (bSet.pair ((omegaOne : bSet B).func i) x ∈ᴮ bSet.prod omegaOne d.testing) = (x ∈ᴮ d.testing) :=
    le_antisymm (bSet.mem_right_of_prod_mem le_rfl) (bSet.prod_mem (le_top.trans ht) le_rfl)
  rw [he]

private theorem namedAtomicFibreLabelGraph_read {Γ : B} (d : ModelRiskCutNames B)
    (t : OmegaScoreIndex B → bSet B) (s x y k : bSet B) (i : OmegaScoreIndex B)
    (hk : Γ ≤ k =ᴮ bSet.pair ((omegaOne : bSet B).func i) x)
    (hx : Γ ≤ x ∈ᴮ d.testing) (hy : Γ ≤ y ∈ᴮ d.labelCarrier) :
    Γ ⊓ (bSet.pair k y ∈ᴮ namedAtomicFibreLabelGraph d t s) =
      Γ ⊓ atomicFibreLabel d (t i) s x y := by
  let G := namedAtomicFibreLabelGraph d t s
  let k' := bSet.pair ((omegaOne : bSet B).func i) x
  have he : Γ ⊓ (bSet.pair k y ∈ᴮ G) = Γ ⊓ (bSet.pair k' y ∈ᴮ G) := by
    apply le_antisymm
    · exact le_inf inf_le_left (bSet.mem_congr (bSet.pair_congr (inf_le_left.trans hk) bSet.bv_refl)
        bSet.bv_refl inf_le_right)
    · exact le_inf inf_le_left (bSet.mem_congr (bSet.pair_congr (bSet.bv_symm (inf_le_left.trans hk)) bSet.bv_refl)
        bSet.bv_refl inf_le_right)
  rw [he,show (bSet.pair k' y ∈ᴮ G) = _ from namedAtomicFibreLabelGraph_lookup d t s x y i,
    ← inf_assoc,inf_eq_left.mpr (le_inf hx hy)]

theorem namedAtomicFibreLabelGraph_typed {Γ : B} (d : ModelRiskCutNames B) (t : OmegaScoreIndex B → bSet B)
    (s : bSet B) (hs : Γ ≤ s ∈ᴮ d.training) (hTarget : ∀ i, Γ ≤ t i ∈ᴮ d.targets)
    (hLab : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph) :
    Γ ≤ bSet.is_func' (bSet.prod omegaOne d.testing) d.labelCarrier (namedAtomicFibreLabelGraph d t s) := by
  let G := namedAtomicFibreLabelGraph d t s
  let K := bSet.prod omegaOne d.testing
  have hSub : Γ ≤ G ⊆ᴮ bSet.prod K d.labelCarrier := bSet.subset.mk_subset
  apply le_inf
  · apply le_iInf
    intro k
    apply le_iInf
    intro l
    apply le_iInf
    intro y
    apply le_iInf
    intro z
    rw [← deduction,← deduction]
    let D := (Γ ⊓ ((bSet.pair k y ∈ᴮ G) ⊓ (bSet.pair l z ∈ᴮ G))) ⊓ (k =ᴮ l)
    have hΓ : D ≤ Γ := inf_le_left.trans inf_le_left
    have hY : D ≤ bSet.pair k y ∈ᴮ G := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have hZ : D ≤ bSet.pair k z ∈ᴮ G := bSet.mem_congr
      (bSet.pair_congr (bSet.bv_symm inf_le_right) bSet.bv_refl) bSet.bv_refl
      (inf_le_left.trans (inf_le_right.trans inf_le_right))
    have hKY := bSet.mem_of_mem_subset (hΓ.trans hSub) hY
    have hKZ := bSet.mem_of_mem_subset (hΓ.trans hSub) hZ
    obtain ⟨j,hj,x,hx,hk⟩ := bSet.mem_prod_iff₂.mp (bSet.mem_left_of_prod_mem hKY)
    have hDJ : D ≤ ⨆ i : OmegaScoreIndex B, j =ᴮ (omegaOne : bSet B).func i :=
      hj.trans_eq (omegaOne_checkedIndex_cover j)
    refine (le_inf le_rfl hDJ).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    let Θ := D ⊓ (j =ᴮ (omegaOne : bSet B).func i)
    have hK : Θ ≤ k =ᴮ bSet.pair ((omegaOne : bSet B).func i) x :=
      bSet.bv_trans (inf_le_left.trans hk) (bSet.pair_congr inf_le_right bSet.bv_refl)
    have hRead (a : bSet B) (ha : D ≤ a ∈ᴮ d.labelCarrier) (hA : D ≤ bSet.pair k a ∈ᴮ G) :
        Θ ≤ atomicFibreLabel d (t i) s x a :=
      ((le_inf le_rfl (inf_le_left.trans hA)).trans_eq
        (namedAtomicFibreLabelGraph_read d t s x a k i hK (inf_le_left.trans hx) (inf_le_left.trans ha))).trans inf_le_right
    exact bSet.eq_of_is_func_of_eq (inf_le_left.trans (hΓ.trans (hLab.trans inf_le_left))) bSet.bv_refl
      (hRead y (bSet.mem_right_of_prod_mem hKY) hY) (hRead z (bSet.mem_right_of_prod_mem hKZ) hZ)
  · apply le_iInf
    intro k
    rw [← deduction]
    let D := Γ ⊓ (k ∈ᴮ K)
    obtain ⟨j,hj,x,hx,hk⟩ := bSet.mem_prod_iff₂.mp (show D ≤ k ∈ᴮ K from inf_le_right)
    have hDJ : D ≤ ⨆ i : OmegaScoreIndex B, j =ᴮ (omegaOne : bSet B).func i :=
      hj.trans_eq (omegaOne_checkedIndex_cover j)
    refine (le_inf le_rfl hDJ).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    let Θ := D ⊓ (j =ᴮ (omegaOne : bSet B).func i)
    have hΓ : Θ ≤ Γ := inf_le_left.trans inf_le_left
    have hK : Θ ≤ k =ᴮ bSet.pair ((omegaOne : bSet B).func i) x :=
      bSet.bv_trans (inf_le_left.trans hk) (bSet.pair_congr inf_le_right bSet.bv_refl)
    have hKey := bSet.prod_mem (hΓ.trans (hTarget i)) (bSet.prod_mem (hΓ.trans hs) (inf_le_left.trans hx))
    have hOut := (le_inf (hΓ.trans ((hLab.trans inf_le_right).trans (iInf_le _ (bSet.pair (t i) (bSet.pair s x)))))
      hKey).trans bv_imp_elim
    refine (le_inf le_rfl hOut).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    apply le_iSup_of_le y
    have hy : Θ ⊓ ((y ∈ᴮ d.labelCarrier) ⊓ atomicFibreLabel d (t i) s x y) ≤ y ∈ᴮ d.labelCarrier :=
      inf_le_right.trans inf_le_left
    refine le_inf hy ?_
    exact ((le_inf le_rfl (inf_le_right.trans inf_le_right)).trans_eq
      (namedAtomicFibreLabelGraph_read d t s x y k i (inf_le_left.trans hK)
        (inf_le_left.trans (inf_le_left.trans hx)) hy).symm).trans inf_le_right

#print axioms namedAtomicBayesHighGraph_lookup
#print axioms namedAtomicFibreLabelGraph_lookup

end A4CH
