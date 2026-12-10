import LeanPapers.DirectSums.ListPACSupport
import LeanPapers.DirectSums.ListIID

/-! The list-DS characterization and the exact PAC product threshold
in the discrete iid model. -/

namespace LeanPapers.DirectSums.Lists

open scoped BigOperators ENNReal
open DS

universe u v w z
variable {X : Type u} {Y : Type v} {Z : Type w} {V : Type z}

theorem expectation_sum {R I : Type*} (p : PMF R) (S : Finset I)
    (f : I → R → ℝ≥0∞) :
    expectation p (fun a => ∑ i ∈ S, f i a) = ∑ i ∈ S, expectation p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [expectation]
  | insert i S hi ih => simp only [Finset.sum_insert hi,expectation_add,ih]

private theorem expected_omit_error (p : PMF (X × Y)) (A : ListPredictor X Y)
    {n : ℕ} (i : Fin (n+1)) :
    expectation (indexedLaw p (n+1)) (fun s => predictionError A (omitRecord s i,s i)) =
      expectedListError p n A := by
  unfold expectedListError
  rw [← indexedLaw_split p i,expectation_map]
  rfl

/-- Deterministic one-inclusion list prediction has expected error at most
`d/(n+1)` when the rank-`k` dimension is bounded by `d`. -/
theorem exists_listPredictor_expected_le_dimension {F : PartialClass X Y} {k d : ℕ}
    (hk : 0 < k) (hF : DefinedAtMost F k d) (n : ℕ) :
    ∃ A : ListPredictor X Y, (∀ s x, (A s x).card ≤ k) ∧
      ∀ p, RealizablePMF F p → expectedListError p n A ≤ (d : ℝ≥0∞)/((n+1 : ℕ) : ℝ≥0∞) := by
  obtain ⟨A,hA,hloo⟩ := exists_listPredictor_leaveOneOut hk hF
  refine ⟨A,hA,?_⟩
  intro p hp
  obtain ⟨f,hf,hfit⟩ := hp
  have h : expectation (indexedLaw p (n+1))
      (fun s => ∑ i, predictionError A (omitRecord s i,s i)) ≤ (d : ℝ≥0∞) :=
    (expectation_mono_on_support _ (fun s hs => hloo n s f hf
      (fun i => hfit _ (indexedLaw_support p hs i)))).trans_eq (expectation_const _ _)
  rw [expectation_sum] at h
  simp_rw [expected_omit_error,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  refine (ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))).mpr ?_
  rwa [mul_comm]

theorem expectedListLearnable_of_definedAtMost {F : PartialClass X Y} {k d : ℕ}
    (hk : 0 < k) (hF : DefinedAtMost F k d) : ExpectedListLearnable F k := by
  intro ε hε
  obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (by simp : (d : ℝ≥0∞) ≠ ⊤) hε.ne')
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨A,hA,hfit⟩ := exists_listPredictor_expected_le_dimension hk hF n
  refine ⟨A,hA,fun p hp => (hfit p hp).trans ?_⟩
  apply ENNReal.div_le_of_le_mul
  have hNpos : (N : ℝ≥0∞) ≠ 0 := ((zero_le _).trans_lt hN).ne'
  have hge : (d : ℝ≥0∞) ≤ (N : ℝ≥0∞)*ε :=
    (ENNReal.div_le_iff_le_mul (Or.inl hε.ne') (Or.inr hNpos)).mp hN.le
  have hle : (N : ℝ≥0∞) ≤ ((n+1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (hn.trans (Nat.le_succ n))
  exact hge.trans ((mul_le_mul_left hle ε).trans_eq (mul_comm _ _))

theorem HasDefinedCube.lowerLength {F : PartialClass X Y} {k n m : ℕ}
    (h : HasDefinedCube F k n) (hm : m ≤ n) : HasDefinedCube F k m := by
  classical
  obtain ⟨x,W,hW,hrep⟩ := h
  letI := Classical.decEq (Fin m → Y)
  let e : Fin m ↪ Fin n := ⟨Fin.castLE hm, Fin.castLE_injective _⟩
  refine ⟨e.trans x,W.image (fun r i => r (e i)),hW.project e,?_⟩
  intro r hr
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨f,hf,hfit⟩ := hrep t ht
  exact ⟨f,hf,fun i => hfit (e i)⟩

theorem unbounded_definedCubes_of_not_finite {F : PartialClass X Y} {k : ℕ}
    (h : ¬∃ d, DefinedAtMost F k d) : ∀ m, HasDefinedCube F k m := by
  intro m
  by_contra hc
  apply h
  refine ⟨m,?_⟩
  intro n hn
  by_contra! hm
  exact hc (hn.lowerLength hm.le)

/-- The realizable discrete PAC list criterion, for partial as well as total
classes and without a finite alphabet assumption. -/
theorem pacListLearnable_iff_definedAtMost {F : PartialClass X Y} {k : ℕ} (hk : 0 < k) :
    PACListLearnable F k ↔ ∃ d, DefinedAtMost F k d := by
  constructor
  · intro hp
    by_contra hbad
    exact not_pacListLearnable_of_unbounded_cubes (unbounded_definedCubes_of_not_finite hbad) hp
  · rintro ⟨d,hd⟩
    exact pacListLearnable_iff_expected.mpr (expectedListLearnable_of_definedAtMost hk hd)

theorem PACListLearnable.monoWidth {F : PartialClass X Y} {k l : ℕ}
    (h : PACListLearnable F k) (hle : k ≤ l) : PACListLearnable F l := by
  intro ε δ hε hδ
  obtain ⟨N,hN⟩ := h ε δ hε hδ
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨A,hA,hRisk⟩ := hN n hn
  exact ⟨A,fun s x => (hA s x).trans hle,hRisk⟩

theorem PACListLearnable.projectLeft {F : PartialClass X Y} {G : PartialClass Z V} {k : ℕ}
    (h : PACListLearnable (Lists.product F G) k) (hG : Nondegenerate G) :
    PACListLearnable F k := by
  obtain ⟨g,hg,z,v,hv⟩ := hG
  exact pacListLearnable_iff_expected.mpr ((pacListLearnable_iff_expected.mp h).projectLeft hg hv)

theorem PACListLearnable.projectRight {F : PartialClass X Y} {G : PartialClass Z V} {k : ℕ}
    (h : PACListLearnable (Lists.product F G) k) (hF : Nondegenerate F) :
    PACListLearnable G k := by
  obtain ⟨f,hf,x,y,hy⟩ := hF
  exact pacListLearnable_iff_expected.mpr ((pacListLearnable_iff_expected.mp h).projectRight hf hy)

/-- The minimum positive PAC list width has a specified finite value. -/
def ExactPACListWidth (F : PartialClass X Y) (k : ℕ) : Prop :=
  0 < k ∧ PACListLearnable F k ∧ ∀ j, 0 < j → j < k → ¬PACListLearnable F j

/-- Exact PAC list tensorization for finite marginal widths. -/
theorem ExactPACListWidth.product {F : PartialClass X Y} {G : PartialClass Z V}
    {a b : ℕ} (hF : ExactPACListWidth F a) (hG : ExactPACListWidth G b)
    (hFn : Nondegenerate F) (hGn : Nondegenerate G) :
    ExactPACListWidth (Lists.product F G) (a*b) := by
  refine ⟨Nat.mul_pos hF.1 hG.1,hF.2.1.product hG.2.1,?_⟩
  intro q hq hqprod h
  by_cases ha : a = 1
  · exact hG.2.2 q hq (by simpa [ha] using hqprod) (h.projectRight hFn)
  by_cases hb : b = 1
  · exact hF.2.2 q hq (by simpa [hb] using hqprod) (h.projectLeft hGn)
  have hap := hF.1
  have hbp := hG.1
  have hFinF : ¬∃ d, DefinedAtMost F (a-1) d :=
    fun hfin => hF.2.2 _ (by omega) (by omega) ((pacListLearnable_iff_definedAtMost (by omega)).mpr hfin)
  have hFinG : ¬∃ d, DefinedAtMost G (b-1) d :=
    fun hfin => hG.2.2 _ (by omega) (by omega) ((pacListLearnable_iff_definedAtMost (by omega)).mpr hfin)
  have hcap : q+1 ≤ (a-1+1)*(b-1+1) := by
    rw [show a-1+1 = a by omega,show b-1+1 = b by omega]
    omega
  exact not_pacListLearnable_product_below_fiber_capacity
    (unbounded_definedCubes_of_not_finite hFinF) (unbounded_definedCubes_of_not_finite hFinG) hcap h

/-- Minimum positive realizable PAC list width in the discrete model,
with infinity when no finite width is learnable. -/
noncomputable def pacListWidth (F : PartialClass X Y) : ℕ∞ := by
  classical
  exact if h : ∃ k, 0 < k ∧ PACListLearnable F k then (Nat.find h : ℕ) else ⊤

theorem one_le_pacListWidth (F : PartialClass X Y) : 1 ≤ pacListWidth F := by
  classical
  unfold pacListWidth
  split
  · rename_i h
    exact_mod_cast (Nat.find_spec h).1
  · exact le_top

private theorem exactPACListWidth_finite {F : PartialClass X Y}
    (h : ∃ k, 0 < k ∧ PACListLearnable F k) :
    ExactPACListWidth F ((by classical exact Nat.find h) : ℕ) := by
  classical
  exact ⟨(Nat.find_spec h).1,(Nat.find_spec h).2,fun _ hp hl hlearn => Nat.find_min h hl ⟨hp,hlearn⟩⟩

theorem pacListWidth_eq_of_exact {F : PartialClass X Y} {k : ℕ}
    (h : ExactPACListWidth F k) : pacListWidth F = (k : ℕ∞) := by
  classical
  let hw : ∃ v, 0 < v ∧ PACListLearnable F v := ⟨k,h.1,h.2.1⟩
  have hFind := Nat.find_min' hw ⟨h.1,h.2.1⟩
  have hGe : k ≤ Nat.find hw := by
    by_contra! hLt
    exact h.2.2 _ (Nat.find_spec hw).1 hLt (Nat.find_spec hw).2
  have heq : Nat.find hw = k := le_antisymm hFind hGe
  simp [pacListWidth,hw,heq]

private theorem pacListWidth_infinite {F : PartialClass X Y}
    (h : ¬∃ k, 0 < k ∧ PACListLearnable F k) : pacListWidth F = ⊤ := by
  classical
  simp [pacListWidth,h]

/-- PAC list widths multiply exactly for the independent product of
nondegenerate partial classes, including infinite widths. -/
theorem pacListWidth_product {F : PartialClass X Y} {G : PartialClass Z V}
    (hFn : Nondegenerate F) (hGn : Nondegenerate G) :
    pacListWidth (Lists.product F G) = pacListWidth F*pacListWidth G := by
  classical
  by_cases hF : ∃ k, 0 < k ∧ PACListLearnable F k
  · by_cases hG : ∃ k, 0 < k ∧ PACListLearnable G k
    · have hFa := exactPACListWidth_finite hF
      have hGa := exactPACListWidth_finite hG
      rw [pacListWidth_eq_of_exact (hFa.product hGa hFn hGn),
        pacListWidth_eq_of_exact hFa,pacListWidth_eq_of_exact hGa]
      norm_cast
    · have hP : ¬∃ k, 0 < k ∧ PACListLearnable (Lists.product F G) k := by
        rintro ⟨k,hk,h⟩
        exact hG ⟨k,hk,h.projectRight hFn⟩
      rw [pacListWidth_infinite hP,pacListWidth_infinite hG,
        ENat.mul_top (ENat.one_le_iff_ne_zero.mp (one_le_pacListWidth F))]
  · have hP : ¬∃ k, 0 < k ∧ PACListLearnable (Lists.product F G) k := by
      rintro ⟨k,hk,h⟩
      exact hF ⟨k,hk,h.projectLeft hGn⟩
    rw [pacListWidth_infinite hP,pacListWidth_infinite hF,
      ENat.top_mul (ENat.one_le_iff_ne_zero.mp (one_le_pacListWidth G))]

end LeanPapers.DirectSums.Lists
