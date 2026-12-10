import A4CHAtomicRiskLower
import A4BooleanGridArithmetic
import A4BooleanGridAddition
import Mathlib.Data.Rat.Floor

/-! The atomic risk formula uses the real checked grid arithmetic in any
Boolean model, including the collapse model. -/

open A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def checkedOrderGraph {F : Type} (tag : F → bSet B) (R : F → F → Prop) : bSet B :=
  bSet.check'' (fun p : {p : F × F // R p.1 p.2} => bSet.pair (tag p.val.1) (tag p.val.2))

private theorem checkedOrderGraph_mem {F : Type} (tag : F → bSet B) (R : F → F → Prop) [DecidableRel R]
    (hTag : ∀ a b, a ≠ b → (tag a =ᴮ tag b) = ⊥) (a b : F) :
    (bSet.pair (tag a) (tag b) ∈ᴮ checkedOrderGraph tag R) = if R a b then ⊤ else ⊥ := by
  rw [checkedOrderGraph,bSet.mem_unfold]
  change (⨆ p : {p : F × F // R p.1 p.2}, (⊤ : B) ⊓
    (bSet.pair (tag a) (tag b) =ᴮ bSet.pair (tag p.val.1) (tag p.val.2))) = _
  simp only [top_inf_eq]
  by_cases h : R a b
  · rw [if_pos h]
    exact le_antisymm le_top (le_iSup_of_le (⟨(a,b),h⟩ : {p : F × F // R p.1 p.2}) bSet.bv_refl)
  · rw [if_neg h]
    apply le_antisymm (iSup_le fun p => ?_) bot_le
    have hp := bSet.pair_eq_pair_iff.mp (show
      (bSet.pair (tag a) (tag b) =ᴮ bSet.pair (tag p.val.1) (tag p.val.2)) ≤ _ from le_rfl)
    by_cases ha : a = p.val.1
    · exact hp.2.trans_eq (hTag _ _ (fun hb => h (by simpa only [← ha,← hb] using p.property)))
    · exact hp.1.trans_eq (hTag _ _ ha)

def atomicGridNames (d : ModelRiskCutNames B) : ModelRiskCutNames B :=
  { d with
    rationals := modelRationalNameCarrier B
    reals := roundedCutCarrier B
    floor := modelFloorGraph B
    natOrder := checkedOrderGraph bSet.of_nat (fun a b : ℕ => a ≤ b)
    succ := checkedOrderGraph bSet.of_nat (fun a b : ℕ => b = a+1)
    addWeight := modelWeightedAddGraph B
    natZero := bSet.of_nat 0
    realZero := groundRealCut B 0
    ratLess := checkedOrderGraph (groundRatTag B) (fun a b : ℚ => a < b)
    gridLess := modelGridLessGraph B }

theorem atomicGridNames_rat_mem (d : ModelRiskCutNames B) (q : ℚ) :
    (⊤ : B) ≤ groundRatTag B q ∈ᴮ (atomicGridNames d).rationals :=
  bSet.mem_mk' (modelRationalNameCarrier B) q

theorem atomicGridNames_rat_lt (d : ModelRiskCutNames B) (a b : ℚ) :
    (bSet.pair (groundRatTag B a) (groundRatTag B b) ∈ᴮ (atomicGridNames d).ratLess) =
      if a < b then ⊤ else ⊥ :=
  checkedOrderGraph_mem (groundRatTag B) (fun a b : ℚ => a < b) (fun _ _ h => groundRatTag_ne h) a b

/-- There are no arithmetic assumptions left in the actual atomic grid. -/
theorem atomicGridNames_arithmetic (d : ModelRiskCutNames B) : AtomicGridArithmetic (atomicGridNames d) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro a
    exact bSet.mem_congr (bSet.bv_symm (groundRealCut_checked a)) bSet.bv_refl (checkedCut_typed a)
  · intro j m
    exact checkedOrderGraph_mem (fun n => (bSet.of_nat n : bSet B)) (fun a b : ℕ => a ≤ b)
      (fun _ _ h => bSet.of_nat_inj' h) j m
  · intro j
    change (⊤ : B) ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)) ∈ᴮ
      checkedOrderGraph bSet.of_nat (fun a b : ℕ => b = a+1)
    rw [checkedOrderGraph_mem (fun n => (bSet.of_nat n : bSet B)) (fun a b : ℕ => b = a+1)
      (fun _ _ h => bSet.of_nat_inj' h),if_pos rfl]
  · intro m j a
    let key (x : bSet B) := bSet.pair (bSet.pair (bSet.of_nat m) x) (bSet.of_nat j)
    have hk : (⊤ : B) ≤ key (groundRealCut B (a:ℝ)) =ᴮ key (checkedCut a) :=
      bSet.pair_congr (bSet.pair_congr bSet.bv_refl (groundRealCut_checked a)) bSet.bv_refl
    have he : (key (groundRealCut B (a:ℝ)) ∈ᴮ modelFloorGraph B) = (key (checkedCut a) ∈ᴮ modelFloorGraph B) :=
      le_antisymm (bSet.mem_congr (le_top.trans hk) bSet.bv_refl le_rfl)
        (bSet.mem_congr (le_top.trans (bSet.bv_symm hk)) bSet.bv_refl le_rfl)
    have hfloor : ⌊(m:ℝ)*(a:ℝ)⌋₊ = ⌊(m:ℚ)*a⌋₊ := by
      rw [← Int.floor_toNat,← Int.floor_toNat]
      have hcast : (m:ℝ)*(a:ℝ) = (((m:ℚ)*a : ℚ):ℝ) := by push_cast; rfl
      rw [hcast,Rat.floor_cast]
    change (key (groundRealCut B (a:ℝ)) ∈ᴮ modelFloorGraph B) = _
    rw [he,hfloor]
    exact modelFloorGraph_checked m j a
  · intro m j p u
    exact bSet.mem_congr
      (bSet.pair_congr (bSet.pair_congr bSet.bv_refl (bSet.pair_congr bSet.bv_refl
        (bSet.pair_congr (bSet.bv_symm (groundRealCut_checked p)) (bSet.bv_symm (groundRealCut_checked u)))))
        (bSet.bv_symm (groundRealCut_checked (u+((j:ℚ)/(m:ℚ))*p)))) bSet.bv_refl
      (modelWeightedAddGraph_checked m j p u)
  · intro m q a ha
    have hc := (modelGridLessGraph_checked (B := B) m q a).trans (if_pos ha)
    exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm (groundRealCut_checked a)))
      bSet.bv_refl) bSet.bv_refl hc.ge

private def atomicZeroMassSets {F : Type} [Fintype F] (x : F → bSet B) (w : F → ℝ) : bSet B :=
  let D := bSet.bv_powerset (atomicCarrier x)
  bSet.subset.mk (u := D) (fun i => bSet.pair (D.func i) (groundRealCut B 0) ∈ᴮ atomicProbabilityGraph x w)

/-- Install the actual finite powerset completions, zero-mass family,
atomic probability graphs and canonical scalar arithmetic. -/
def namedAtomicExperiment {Tr Te : Type} [Fintype Tr] [Fintype Te]
    (d : ModelRiskCutNames B) (train : Tr → bSet B) (test : Te → bSet B) (u : Tr → ℚ) (v : Te → ℚ) :
    ModelRiskCutNames B :=
  { atomicGridNames d with
    training := atomicCarrier train
    testing := atomicCarrier test
    trainComplete := bSet.bv_powerset (atomicCarrier train)
    testComplete := bSet.bv_powerset (atomicCarrier test)
    trainNull := atomicZeroMassSets train (fun i => (u i:ℝ))
    trainMeasure := atomicProbabilityGraph train (fun i => (u i:ℝ))
    testMeasure := atomicProbabilityGraph test (fun i => (v i:ℝ)) }

theorem namedAtomicExperiment_arithmetic {Tr Te : Type} [Fintype Tr] [Fintype Te]
    (d : ModelRiskCutNames B) (train : Tr → bSet B) (test : Te → bSet B) (u : Tr → ℚ) (v : Te → ℚ) :
    AtomicGridArithmetic (namedAtomicExperiment d train test u v) := by
  have h := atomicGridNames_arithmetic d
  exact ⟨h.natZero,h.realZero,h.realMem,h.natOrder,h.successor,h.floor,h.addWeight,h.compare⟩

open LeanPapers.DirectSums.Risk in
/-- In the actual finite atomic Boolean experiment, the Bayes value of
a supported finite prior gives a strict lower cut for every admissible rule. -/
theorem namedAtomicExperiment_riskLower {Tr Te Θ O Y : Type}
    [Fintype Tr] [Fintype Te] [Fintype Θ] [Fintype O] [Fintype Y] [Nonempty Y]
    {Γ : B} (d : ModelRiskCutNames B)
    (π : Law Θ) (t : Θ → bSet B) (train : Tr → bSet B) (test : Te → bSet B)
    (u : Tr → ℚ) (v : Te → ℚ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (huTotal : ∑ i, u i = 1) (hvTotal : ∑ i, v i = 1)
    (hTrainSep : ∀ i j, i ≠ j → (train i =ᴮ train j) = ⊥)
    (hTestSep : ∀ i j, i ≠ j → (test i =ᴮ test j) = ⊥)
    (obs : Tr → Te → Θ → O) (label : Tr → Te → Θ → Y) (a : O → bSet B) (y : Y → bSet B)
    (hSep : ∀ u v, u ≠ v → (y u =ᴮ y v) = ⊥)
    (hTargets : ∀ i, Γ ≤ t i ∈ᴮ d.targets)
    (hObs : Γ ≤ bSet.is_func d.obsGraph) (hLab : Γ ≤ bSet.is_func d.labelGraph)
    (hO : ∀ j k i, Γ ≤ bSet.pair (bSet.pair (t i) (bSet.pair (train j) (test k))) (a (obs j k i)) ∈ᴮ d.obsGraph)
    (hL : ∀ j k i, Γ ≤ bSet.pair (bSet.pair (t i) (bSet.pair (train j) (test k))) (y (label j k i)) ∈ᴮ d.labelGraph)
    (threshold q : ℚ) (hQ : threshold < q)
    (hBayes : atomicTestFirstBayes (rationalAtomLaw u hu huTotal) (rationalAtomLaw v hv hvTotal) π obs label < 1-(q:ℝ)) :
    Γ ≤ riskLowerValue (namedAtomicExperiment d train test u v) (groundRatTag B threshold) := by
  have hLess : Γ ≤ bSet.pair (groundRatTag B threshold) (groundRatTag B q) ∈ᴮ (atomicGridNames d).ratLess := by
    rw [atomicGridNames_rat_lt,if_pos hQ]
    exact le_top
  exact atomicNamedPrior_riskLower _ (namedAtomicExperiment_arithmetic d train test u v) π t train test u v
    hu hv huTotal hvTotal rfl rfl rfl rfl hTrainSep hTestSep obs label a y hSep hTargets hObs hLab hO hL threshold q
    (le_top.trans (atomicGridNames_rat_mem d q)) hLess hBayes

#print axioms atomicGridNames_arithmetic
#print axioms namedAtomicExperiment_riskLower

end A4CH
