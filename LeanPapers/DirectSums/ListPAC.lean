import LeanPapers.DirectSums.LocalProfile
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Discrete realizable expected list error

The training distribution is an arbitrary probability mass function. Its
records are independent draws, and a further independent draw is used for
the expected test error. The product row law may correlate the two inputs.
-/

namespace LeanPapers.DirectSums.Lists

open scoped ENNReal

universe u v w z
variable {X : Type u} {Y : Type v} {Z : Type w} {V : Type z}

noncomputable section

/-- Expectation of a nonnegative extended-real statistic under a discrete law. -/
def expectation {A : Type*} (p : PMF A) (f : A → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, p a * f a

theorem expectation_mono {A : Type*} (p : PMF A) {f g : A → ℝ≥0∞}
    (h : ∀ a, f a ≤ g a) : expectation p f ≤ expectation p g :=
  ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a) _

theorem expectation_add {A : Type*} (p : PMF A) (f g : A → ℝ≥0∞) :
    expectation p (fun a => f a + g a) = expectation p f + expectation p g := by
  simp only [expectation, mul_add, ENNReal.tsum_add]

theorem expectation_bind {A B : Type*} (p : PMF A) (q : A → PMF B) (f : B → ℝ≥0∞) :
    expectation (p.bind q) f = expectation p (fun a => expectation (q a) f) := by
  simp only [expectation, PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc, ENNReal.tsum_mul_left]

private theorem expectation_pure {A : Type*} (a : A) (f : A → ℝ≥0∞) :
    expectation (PMF.pure a) f = f a := by
  classical
  simp [expectation, PMF.pure_apply, ite_mul]

theorem expectation_map {A B : Type*} (p : PMF A) (g : A → B) (f : B → ℝ≥0∞) :
    expectation (p.map g) f = expectation p (f ∘ g) := by
  rw [← PMF.bind_pure_comp, expectation_bind]
  simp [Function.comp_def,expectation_pure]

/-- The law of the ordered iid training records. -/
def trainingLaw {A : Type*} (p : PMF A) : ℕ → PMF (List A)
  | 0 => PMF.pure []
  | n+1 => p.bind (fun a => (trainingLaw p n).map (a :: ·))

theorem trainingLaw_map {A B : Type*} (p : PMF A) (f : A → B) (n : ℕ) :
    (trainingLaw p n).map (List.map f) = trainingLaw (p.map f) n := by
  induction n with
  | zero => simp [trainingLaw, PMF.pure_map]
  | succ n ih =>
    simp only [trainingLaw, PMF.map_bind, PMF.bind_map, Function.comp_def]
    congr 1
    funext a
    rw [← ih, PMF.map_comp, PMF.map_comp]
    rfl

/-- The training records followed by an independent test record. -/
def experiment {A : Type*} (p : PMF A) (n : ℕ) : PMF (List A × A) :=
  (trainingLaw p n).bind (fun s => p.map (fun r => (s,r)))

theorem experiment_map {A B : Type*} (p : PMF A) (f : A → B) (n : ℕ) :
    (experiment p n).map (fun r => (r.1.map f, f r.2)) = experiment (p.map f) n := by
  unfold experiment
  rw [PMF.map_bind, ← trainingLaw_map, PMF.bind_map]
  congr 1
  funext r
  simp only [Function.comp_def, PMF.map_comp]

abbrev ListPredictor (X : Type u) (Y : Type v) := List (X × Y) → X → Finset Y

def predictionError (q : ListPredictor X Y) (v : List (X × Y) × (X × Y)) : ℝ≥0∞ := by
  classical
  exact if v.2.2 ∈ q v.1 v.2.1 then 0 else 1

def expectedListError (p : PMF (X × Y)) (n : ℕ) (A : ListPredictor X Y) : ℝ≥0∞ :=
  expectation (experiment p n) (predictionError A)

def RealizablePMF (F : PartialClass X Y) (p : PMF (X × Y)) : Prop :=
  ∃ f ∈ F, ∀ r ∈ p.support, f r.1 = some r.2

/-- Distribution-free list learning in the discrete expected-error model. -/
def ExpectedListLearnable (F : PartialClass X Y) (k : ℕ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ A : ListPredictor X Y,
    (∀ s x, (A s x).card ≤ k) ∧
      ∀ p, RealizablePMF F p → expectedListError p n A ≤ ε

private def leftRecord (r : (X × Z) × (Y × V)) : X × Y := (r.1.1,r.2.1)
private def rightRecord (r : (X × Z) × (Y × V)) : Z × V := (r.1.2,r.2.2)

def productPredictor (A : ListPredictor X Y) (B : ListPredictor Z V) :
    ListPredictor (X × Z) (Y × V) :=
  fun s x => A (s.map leftRecord) x.1 ×ˢ B (s.map rightRecord) x.2

private theorem jointError_le (A : ListPredictor X Y) (B : ListPredictor Z V)
    (d : List ((X × Z) × (Y × V)) × ((X × Z) × (Y × V))) :
    predictionError (productPredictor A B) d ≤
      predictionError A (d.1.map leftRecord,leftRecord d.2) +
        predictionError B (d.1.map rightRecord,rightRecord d.2) := by
  classical
  by_cases hl : d.2.2.1 ∈ A (d.1.map leftRecord) d.2.1.1
  all_goals by_cases hr : d.2.2.2 ∈ B (d.1.map rightRecord) d.2.1.2
  all_goals simp [predictionError,productPredictor,leftRecord,rightRecord,hl,hr]

theorem expectedListError_product_le (p : PMF ((X × Z) × (Y × V))) (n : ℕ)
    (A : ListPredictor X Y) (B : ListPredictor Z V) :
    expectedListError p n (productPredictor A B) ≤
      expectedListError (p.map leftRecord) n A + expectedListError (p.map rightRecord) n B := by
  unfold expectedListError
  refine (expectation_mono _ (jointError_le A B)).trans_eq ?_
  rw [expectation_add, ← experiment_map, ← experiment_map, expectation_map, expectation_map]
  rfl

private theorem realizableMarginals {F : PartialClass X Y} {G : PartialClass Z V}
    {p : PMF ((X × Z) × (Y × V))} (hp : RealizablePMF (product F G) p) :
    RealizablePMF F (p.map leftRecord) ∧ RealizablePMF G (p.map rightRecord) := by
  obtain ⟨_,⟨f,hf,g,hg,rfl⟩,hfit⟩ := hp
  have hpairs (r : (X × Z) × (Y × V)) (hr : r ∈ p.support) :
      f r.1.1 = some r.2.1 ∧ g r.1.2 = some r.2.2 := by
    have h := hfit r hr
    change pairLabels (f r.1.1) (g r.1.2) = some r.2 at h
    cases hf' : f r.1.1 <;> cases hg' : g r.1.2 <;> simp [pairLabels,hf',hg'] at h ⊢
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  refine ⟨⟨f,hf,?_⟩,⟨g,hg,?_⟩⟩
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact (hpairs q hq).1
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact (hpairs q hq).2

/-- The upper bound of PAC list tensorization for the discrete expected-error model. -/
theorem ExpectedListLearnable.product {F : PartialClass X Y} {G : PartialClass Z V}
    {a b : ℕ} (ha : ExpectedListLearnable F a) (hb : ExpectedListLearnable G b) :
    ExpectedListLearnable (Lists.product F G) (a*b) := by
  intro ε hε
  have he : 0 < ε/2 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
  obtain ⟨N,hN⟩ := ha (ε/2) he
  obtain ⟨M,hM⟩ := hb (ε/2) he
  refine ⟨max N M,?_⟩
  intro n hn
  obtain ⟨A,hA,hLossA⟩ := hN n ((le_max_left _ _).trans hn)
  obtain ⟨B,hB,hLossB⟩ := hM n ((le_max_right _ _).trans hn)
  refine ⟨productPredictor A B,fun s x => ?_,?_⟩
  · rw [productPredictor, Finset.card_product]
    exact Nat.mul_le_mul (hA _ _) (hB _ _)
  · intro p hp
    obtain ⟨hF,hG⟩ := realizableMarginals hp
    refine (expectedListError_product_le p n A B).trans ?_
    have hsum := add_le_add (hLossA _ hF) (hLossB _ hG)
    rwa [ENNReal.add_halves] at hsum


/-- Transforming each record through a fixed relabeling and projecting
predicted labels does not increase the required list width. -/
theorem ExpectedListLearnable.pullback {F : PartialClass X Y} {G : PartialClass Z V} {k : ℕ}
    (h : ExpectedListLearnable G k) (encodeInput : X → Z) (encodeLabel : Y → V)
    (decodeLabel : V → Y) (hInv : Function.LeftInverse decodeLabel encodeLabel)
    (hConcept : ∀ f ∈ F, ∃ g ∈ G, ∀ x y, f x = some y → g (encodeInput x) = some (encodeLabel y)) :
    ExpectedListLearnable F k := by
  classical
  let encode (r : X × Y) := (encodeInput r.1, encodeLabel r.2)
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨A,hcard,hFit⟩ := hN n hn
  let B (s : List (X × Y)) (x : X) := (A (s.map encode) (encodeInput x)).image decodeLabel
  refine ⟨B,fun s x => Finset.card_image_le.trans (hcard _ _),?_⟩
  intro p hp
  have hp' : RealizablePMF G (p.map encode) := by
    obtain ⟨f,hf,hfit⟩ := hp
    obtain ⟨g,hg,hgfit⟩ := hConcept f hf
    refine ⟨g,hg,?_⟩
    intro r hr
    obtain ⟨s,hs,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact hgfit s.1 s.2 (hfit s hs)
  refine le_trans ?_ (hFit _ hp')
  unfold expectedListError
  rw [← experiment_map,expectation_map]
  apply expectation_mono
  intro v
  by_cases hv : encodeLabel v.2.2 ∈ A (v.1.map encode) (encodeInput v.2.1)
  · have hm : v.2.2 ∈ B v.1 v.2.1 := Finset.mem_image.mpr ⟨_,hv,hInv _⟩
    simp [predictionError,encode,hv,hm]
  · simp [predictionError,encode,hv]
    split <;> simp

theorem ExpectedListLearnable.projectLeft {F : PartialClass X Y} {G : PartialClass Z V} {k : ℕ}
    (h : ExpectedListLearnable (Lists.product F G) k)
    {g : Z → Option V} (hg : g ∈ G) {z : Z} {v : V} (hv : g z = some v) :
    ExpectedListLearnable F k := by
  refine h.pullback (fun x => (x,z)) (fun y => (y,v)) Prod.fst (fun _ => rfl) ?_
  intro f hf
  refine ⟨fun t => pairLabels (f t.1) (g t.2),⟨f,hf,g,hg,rfl⟩,?_⟩
  intro x y hx
  simp [pairLabels,hx,hv]

theorem ExpectedListLearnable.projectRight {F : PartialClass X Y} {G : PartialClass Z V} {k : ℕ}
    (h : ExpectedListLearnable (Lists.product F G) k)
    {f : X → Option Y} (hf : f ∈ F) {x : X} {y : Y} (hy : f x = some y) :
    ExpectedListLearnable G k := by
  refine h.pullback (fun z => (x,z)) (fun v => (y,v)) Prod.snd (fun _ => rfl) ?_
  intro g hg
  refine ⟨fun (t : X × Z) => pairLabels (f t.1) (g t.2),⟨f,hf,g,hg,rfl⟩,?_⟩
  intro z v hz
  simp [pairLabels,hy,hz]

/-- The population error of an individual predictor produced by a sample. -/
def populationListError (p : PMF (X × Y)) (A : ListPredictor X Y) (s : List (X × Y)) : ℝ≥0∞ :=
  expectation p (fun r => predictionError A (s,r))

theorem expectation_const {A : Type*} (p : PMF A) (c : ℝ≥0∞) :
    expectation p (fun _ => c) = c := by
  rw [expectation,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem populationListError_le_one (p : PMF (X × Y)) (A : ListPredictor X Y)
    (s : List (X × Y)) : populationListError p A s ≤ 1 := by
  refine (expectation_mono p (f := fun r => predictionError A (s,r)) (g := fun _ => 1) ?_).trans_eq
    (expectation_const _ _)
  intro r
  classical
  by_cases hr : r.2 ∈ A s r.1 <;> simp [predictionError,hr]

theorem expectedListError_eq_training (p : PMF (X × Y)) (n : ℕ) (A : ListPredictor X Y) :
    expectedListError p n A = expectation (trainingLaw p n) (populationListError p A) := by
  unfold expectedListError experiment populationListError
  rw [expectation_bind]
  simp only [expectation_map, Function.comp_def]

noncomputable def badEventIndicator (p : PMF (X × Y)) (A : ListPredictor X Y)
    (ε : ℝ≥0∞) (s : List (X × Y)) : ℝ≥0∞ :=
  if ε < populationListError p A s then 1 else 0

/-- Probability that the trained predictor has population list error above
the requested tolerance. -/
def failureProbability (p : PMF (X × Y)) (n : ℕ) (A : ListPredictor X Y)
    (ε : ℝ≥0∞) : ℝ≥0∞ :=
  expectation (trainingLaw p n) (badEventIndicator p A ε)

def PACListLearnable (F : PartialClass X Y) (k : ℕ) : Prop :=
  ∀ (ε δ : ℝ≥0∞), 0 < ε → 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∃ A : ListPredictor X Y,
    (∀ s x, (A s x).card ≤ k) ∧
      ∀ p, RealizablePMF F p → failureProbability p n A ε ≤ δ

private theorem expectedListError_le_pac (p : PMF (X × Y)) (n : ℕ) (A : ListPredictor X Y)
    (ε : ℝ≥0∞) : expectedListError p n A ≤ ε + failureProbability p n A ε := by
  rw [expectedListError_eq_training, failureProbability]
  calc
    _ ≤ expectation (trainingLaw p n) (fun s => ε + badEventIndicator p A ε s) := by
      apply expectation_mono
      intro s
      by_cases h : ε < populationListError p A s
      · exact (populationListError_le_one p A s).trans (by simp [badEventIndicator,h])
      · simpa [badEventIndicator,h] using le_of_not_gt h
    _ = _ := by rw [expectation_add,expectation_const]

private theorem markov_listError (p : PMF (X × Y)) (n : ℕ) (A : ListPredictor X Y)
    (ε : ℝ≥0∞) : ε*failureProbability p n A ε ≤ expectedListError p n A := by
  rw [failureProbability,expectedListError_eq_training]
  have hm (s : List (X × Y)) :
      ε * badEventIndicator p A ε s ≤ populationListError p A s := by
    by_cases h : ε < populationListError p A s
    · simpa [badEventIndicator,h] using h.le
    · simp [badEventIndicator,h]
  have he := expectation_mono (trainingLaw p n) hm
  simpa only [expectation,mul_left_comm,ENNReal.tsum_mul_left] using he

/-- Vanishing expected error and the PAC tolerance-confidence condition agree
in this discrete model. -/
theorem pacListLearnable_iff_expected {F : PartialClass X Y} {k : ℕ} :
    PACListLearnable F k ↔ ExpectedListLearnable F k := by
  constructor
  · intro h ε hε
    have he : 0 < ε/2 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
    obtain ⟨N,hN⟩ := h _ _ he he
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨A,hA,hFit⟩ := hN n hn
    refine ⟨A,hA,?_⟩
    intro p hp
    exact (expectedListError_le_pac p n A (ε/2)).trans
      ((add_le_add_right (hFit p hp) _).trans_eq (ENNReal.add_halves _))
  · intro h ε δ hε hδ
    let e := min ε 1
    have he : 0 < e := lt_min hε (by norm_num)
    have hetop : e ≠ ⊤ := ne_of_lt ((min_le_right ε 1).trans_lt (by norm_num))
    have hprod : 0 < e*δ := pos_iff_ne_zero.mpr (mul_ne_zero he.ne' hδ.ne')
    obtain ⟨N,hN⟩ := h (e*δ) hprod
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨A,hA,hFit⟩ := hN n hn
    refine ⟨A,hA,?_⟩
    intro p hp
    have hmono : failureProbability p n A ε ≤ failureProbability p n A e := by
      apply expectation_mono
      intro s
      by_cases hεs : ε < populationListError p A s
      · have hes : e < populationListError p A s := (min_le_left ε 1).trans_lt hεs
        simp [badEventIndicator,hεs,hes]
      · simp [badEventIndicator,hεs]
    exact hmono.trans ((ENNReal.mul_le_mul_iff_right he.ne' hetop).mp
      ((markov_listError p n A e).trans (hFit p hp)))

theorem PACListLearnable.product {F : PartialClass X Y} {G : PartialClass Z V}
    {a b : ℕ} (ha : PACListLearnable F a) (hb : PACListLearnable G b) :
    PACListLearnable (Lists.product F G) (a*b) :=
  pacListLearnable_iff_expected.mpr ((pacListLearnable_iff_expected.mp ha).product
    (pacListLearnable_iff_expected.mp hb))

end

end LeanPapers.DirectSums.Lists
