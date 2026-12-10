import LeanPapers.DirectSums.ListPAC
import LeanPapers.DirectSums.DSFiberBound
import Mathlib.Probability.Distributions.Uniform

/-! Quantitative lower bounds for list learners from finite pseudocubes. -/

namespace LeanPapers.DirectSums.Lists

open scoped BigOperators Classical ENNReal
open DS

variable {X Y : Type*}

private noncomputable def failedRows {I : Type*} (W : Finset (I → Y))
    (i : I) (menu : (I → Y) → Finset Y) : Finset (I → Y) :=
  W.filter (fun r => r i ∉ menu r)

@[simp] private theorem mem_failedRows {I : Type*} {W : Finset (I → Y)} {i : I}
    {menu : (I → Y) → Finset Y} {r : I → Y} :
    r ∈ failedRows W i menu ↔ r ∈ W ∧ r i ∉ menu r := by
  classical
  simp [failedRows]

/-- In each deletion fiber at least a `1/(k+1)` fraction of rows fail
under any decoder that only sees the other coordinates. -/
theorem cube_miss_count {m k : ℕ} {W : Finset (Fin (m+1) → Y)}
    (hc : Cube k W) (i : Fin (m+1)) (menu : (Fin (m+1) → Y) → Finset Y)
    (hWidth : ∀ r, (menu r).card ≤ k)
    (hData : ∀ r t, SameOff i r t → menu r = menu t) :
    W.card ≤ (k+1) * (failedRows W i menu).card := by
  classical
  let D := failedRows W i menu
  let Z := W.image (deleteCoord i)
  have hD (r) (hr : r ∈ D) : deleteCoord i r ∈ Z :=
    Finset.mem_image_of_mem _ (mem_failedRows.mp hr).1
  rw [show W.card = ∑ z ∈ Z, (deletionFiber W i z).card from
      Finset.card_eq_sum_card_image _ W,
    show (failedRows W i menu).card =
      ∑ z ∈ Z, (D.filter (fun r => deleteCoord i r = z)).card from
      Finset.card_eq_sum_card_fiberwise hD,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
  let S := deletionFiber W i (deleteCoord i r)
  let miss := D.filter (fun t => deleteCoord i t = deleteCoord i r)
  let hit := S.filter (fun t => t i ∈ menu t)
  have hhit : hit.card ≤ k := by
    refine (Finset.card_le_card_of_injOn (fun t => t i) (t := menu r) ?_ ?_).trans (hWidth r)
    · intro t ht
      obtain ⟨htS,ht⟩ := Finset.mem_filter.mp ht
      rw [← hData t r ((deleteCoord_eq_iff i t r).mp (mem_deletionFiber.mp htS).2)]
      exact ht
    · intro s hs t ht heq
      have hs' := (mem_deletionFiber.mp (Finset.mem_filter.mp hs).1).2
      have ht' := (mem_deletionFiber.mp (Finset.mem_filter.mp ht).1).2
      exact fiber_coord_inj ((deleteCoord_eq_iff i s r).mp hs') ((deleteCoord_eq_iff i t r).mp ht') heq
  have hLarge : k+1 ≤ S.card := by
    have hEq : S = directionFiber W i r := by
      ext t
      simp [S,directionFiber,deleteCoord_eq_iff]
    rw [hEq]
    exact (cube_iff_fiber_card.mp hc).2 _ hr i
  have hEq : miss = S \ hit := by
    ext t
    simp only [miss, S, D, hit, Finset.mem_sdiff, Finset.mem_filter, mem_failedRows, mem_deletionFiber]
    tauto
  have hsum : miss.card + hit.card = S.card := by
    rw [hEq,Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)]
  have hmiss : 1 ≤ miss.card := by omega
  change S.card ≤ (k+1)*miss.card
  rw [Nat.add_mul,Nat.one_mul]
  have hm := Nat.mul_le_mul_left k hmiss
  omega


private theorem trainingLaw_support_length {A : Type*} (p : PMF A) {n : ℕ} {s : List A}
    (h : s ∈ (trainingLaw p n).support) : s.length = n := by
  induction n generalizing s with
  | zero =>
    simp [trainingLaw] at h
    simp [h]
  | succ n ih =>
    have h' : s ∈ (p.bind (fun a => (trainingLaw p n).map (a :: ·))).support := h
    obtain ⟨a, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp h'
    obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    simp [ih ht]

theorem expectation_mono_on_support {A : Type*} (p : PMF A) {f g : A → ℝ≥0∞}
    (h : ∀ a ∈ p.support, f a ≤ g a) : expectation p f ≤ expectation p g := by
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_right (h a ha) _
  · have hz : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [hz]

private theorem expectation_exchange {A B : Type*} (p : PMF A) (q : PMF B)
    (f : A → B → ℝ≥0∞) :
    expectation p (fun a => expectation q (f a)) =
      expectation q (fun b => expectation p (fun a => f a b)) := by
  simp only [expectation, ← ENNReal.tsum_mul_left, ← mul_assoc]
  rw [ENNReal.tsum_comm]
  exact tsum_congr (fun b => tsum_congr (fun a => by rw [mul_comm (p a) (q b)]))

private theorem expectation_uniform {A : Type*} (S : Finset A) (hS : S.Nonempty)
    (f : A → ℝ≥0∞) :
    expectation (PMF.uniformOfFinset S hS) f = (S.card : ℝ≥0∞)⁻¹ * ∑ a ∈ S, f a := by
  unfold expectation
  rw [tsum_eq_sum (s := S), Finset.mul_sum]
  · exact Finset.sum_congr rfl fun a ha => by rw [PMF.uniformOfFinset_apply_of_mem hS ha]
  · intro a ha
    rw [PMF.uniformOfFinset_apply_of_notMem hS ha, zero_mul]

private theorem expectation_uniform_indicator {A : Type*} (S : Finset A) (hS : S.Nonempty)
    (P : A → Prop) [DecidablePred P] :
    expectation (PMF.uniformOfFinset S hS) (fun a => if P a then 1 else 0) =
      ((S.filter P).card : ℝ≥0∞) / (S.card : ℝ≥0∞) := by
  rw [expectation_uniform, ENNReal.div_eq_inv_mul, ← Finset.sum_filter, Finset.sum_const]
  simp only [nsmul_one]

theorem expectation_mul {A : Type*} (p : PMF A) (c : ℝ≥0∞) (f : A → ℝ≥0∞) :
    expectation p (fun a => c*f a) = c*expectation p f := by
  unfold expectation
  simp only [mul_left_comm (a := _ ) (b := c), ENNReal.tsum_mul_left]

/-- Averaging decoder error on a cube over an unseen query leaves at least
one rejected label in each fiber, in the precise fractional form. -/
theorem mean_error_at_unseen_query {m k : ℕ} {W : Finset (Fin (m+1) → Y)}
    (hc : Cube k W) (x : Fin (m+1) ↪ X) (A : ListPredictor X Y)
    (hA : ∀ s x, (A s x).card ≤ k) (s : List (Fin (m+1))) (i : Fin (m+1))
    (hi : i ∉ s) :
    ((k+1 : ℕ) : ℝ≥0∞)⁻¹ ≤ expectation (PMF.uniformOfFinset W hc.nonempty)
      (fun u => predictionError A (s.map (fun j => (x j,u j)),(x i,u i))) := by
  classical
  let menu (u : Fin (m+1) → Y) := A (s.map (fun j => (x j,u j))) (x i)
  have hData (u v) (h : SameOff i u v) : menu u = menu v := by
    have hmap : s.map (fun j => (x j,u j)) = s.map (fun j => (x j,v j)) :=
      List.map_congr_left (fun j hj => Prod.ext rfl (h j (fun he => hi (he ▸ hj))))
    exact congrArg (fun M => A M (x i)) hmap
  have hcnt := cube_miss_count hc i menu (fun _ => hA _ _) hData
  have hcpos : (0 : ℝ≥0∞) < W.card := by exact_mod_cast Finset.card_pos.mpr hc.nonempty
  have hkpos : ((k+1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hcount : (W.card : ℝ≥0∞) ≤ ((k+1 : ℕ) : ℝ≥0∞) * ((failedRows W i menu).card : ℝ≥0∞) := by
    exact_mod_cast hcnt
  have hind : (fun u => predictionError A (s.map fun j => (x j,u j),(x i,u i))) =
      fun u => if u i ∉ menu u then (1 : ℝ≥0∞) else 0 := by
    funext u
    by_cases hu : u i ∈ menu u <;> simp [predictionError,menu,hu]
  rw [hind,expectation_uniform_indicator]
  change ((k+1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((failedRows W i menu).card : ℝ≥0∞) / (W.card : ℝ≥0∞)
  refine (ENNReal.le_div_iff_mul_le (Or.inl hcpos.ne') (Or.inl (by simp))).mpr ?_
  rw [← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_of_le_mul' hcount


/-- A finite rank-`k` cube realized at defined coordinates of a partial class. -/
def HasDefinedCube (F : PartialClass X Y) (k m : ℕ) : Prop :=
  ∃ x : Fin m ↪ X, ∃ W : Finset (Fin m → Y), Cube k W ∧
    ∀ u ∈ W, ∃ f ∈ F, ∀ i, f (x i) = some (u i)

private theorem unseen_uniform_mass {m n : ℕ} (s : List (Fin (m+1)))
    (hs : s.length = n) (hm : 2*n ≤ m+1) :
    (1/2 : ℝ≥0∞) ≤ expectation (PMF.uniformOfFintype (Fin (m+1)))
      (fun i => if i ∉ s then 1 else 0) := by
  classical
  rw [PMF.uniformOfFintype, expectation_uniform_indicator]
  let U := (Finset.univ : Finset (Fin (m+1))).filter (fun i => i ∉ s)
  have hu : U = Finset.univ \ s.toFinset := by
    ext i
    simp [U]
  have hcards : U.card = (m+1) - s.toFinset.card := by
    rw [hu,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have hlen : s.toFinset.card ≤ n := hs ▸ List.toFinset_card_le s
  have hcu : m+1 ≤ 2*U.card := by omega
  have hcu' : ((m+1 : ℕ) : ℝ≥0∞) ≤ 2*(U.card : ℝ≥0∞) := by exact_mod_cast hcu
  simp only [Finset.card_univ,Fintype.card_fin]
  change (1/2 : ℝ≥0∞) ≤ (U.card : ℝ≥0∞) / ↑(m+1)
  refine (ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))).mpr ?_
  rw [ENNReal.div_eq_inv_mul, mul_one, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_of_le_mul' hcu'

/-- Arbitrarily large rank-`k` pseudocubes rule out distribution-free
width-`k` list learning in the discrete expected-error model. A uniform
law on a finite witness and uniform averaging over its rows suffice. -/
theorem not_expectedListLearnable_of_unbounded_cubes {F : PartialClass X Y} {k : ℕ}
    (hC : ∀ m, HasDefinedCube F k m) : ¬ExpectedListLearnable F k := by
  classical
  intro hLearn
  let oneFiberFraction : ℝ≥0∞ := ((k+1 : ℕ) : ℝ≥0∞)⁻¹
  have hFractionPos : oneFiberFraction ≠ 0 := by simp [oneFiberFraction]
  have hFractionFinite : oneFiberFraction ≠ ⊤ := by simp [oneFiberFraction]
  let ε : ℝ≥0∞ := oneFiberFraction*(1/4)
  have hε : 0 < ε := pos_iff_ne_zero.mpr (mul_ne_zero hFractionPos (by norm_num))
  obtain ⟨n,hn⟩ := hLearn ε hε
  obtain ⟨A,hA,hFit⟩ := hn n le_rfl
  let m := 2*n
  obtain ⟨x,W,hCube,hReal⟩ := hC (m+1)
  let draws : PMF (Fin (m+1)) := PMF.uniformOfFintype _
  let words := PMF.uniformOfFinset W hCube.nonempty
  let lab (u : Fin (m+1) → Y) (i : Fin (m+1)) := (x i,u i)
  let miss (u : Fin (m+1) → Y) (s : List (Fin (m+1))) (i : Fin (m+1)) :=
    predictionError A (s.map (lab u),lab u i)
  have hRealPMF (u : Fin (m+1) → Y) (hu : u ∈ words.support) :
      RealizablePMF F (draws.map (lab u)) := by
    have huW : u ∈ W := (PMF.mem_support_uniformOfFinset_iff hCube.nonempty u).mp hu
    obtain ⟨f,hf,hfit⟩ := hReal u huW
    refine ⟨f,hf,?_⟩
    intro r hr
    obtain ⟨i,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact hfit i
  have hUpper : expectation words (fun u => expectedListError (draws.map (lab u)) n A) ≤ ε := by
    refine (expectation_mono_on_support words (g := fun _ => ε) ?_).trans_eq (expectation_const _ _)
    exact fun u hu => hFit _ (hRealPMF u hu)
  have hLoss (u : Fin (m+1) → Y) : expectedListError (draws.map (lab u)) n A =
      expectation (trainingLaw draws n) (fun s => expectation draws (miss u s)) := by
    unfold expectedListError
    rw [← experiment_map,expectation_map,experiment,expectation_bind]
    simp only [expectation_map,Function.comp_def,miss]
  have hSwap :
      expectation words (fun u => expectedListError (draws.map (lab u)) n A) =
        expectation (trainingLaw draws n)
          (fun s => expectation draws (fun i => expectation words (fun u => miss u s i))) := by
    simp_rw [hLoss]
    rw [expectation_exchange words (trainingLaw draws n)]
    congr 1
    funext s
    exact expectation_exchange _ _ _
  have hLower : oneFiberFraction*(1/2) ≤ expectation (trainingLaw draws n)
      (fun s => expectation draws (fun i => expectation words (fun u => miss u s i))) := by
    rw [← expectation_const (trainingLaw draws n) (oneFiberFraction*(1/2))]
    apply expectation_mono_on_support
    intro s hs
    calc
      _ ≤ oneFiberFraction * expectation draws (fun i => if i ∉ s then 1 else 0) := by
        exact mul_le_mul_right (unseen_uniform_mass s (trainingLaw_support_length draws hs) (by omega)) _
      _ = expectation draws (fun i => oneFiberFraction*(if i ∉ s then 1 else 0)) := (expectation_mul _ _ _).symm
      _ ≤ _ := by
        apply expectation_mono
        intro i
        by_cases hi : i ∉ s
        · rw [if_pos hi,mul_one]
          exact mean_error_at_unseen_query hCube x A hA s i hi
        · simp [hi]
  have hbad : oneFiberFraction*(1/2) ≤ ε := hLower.trans (hSwap.ge.trans hUpper)
  have hgood : ε < oneFiberFraction*(1/2) := by
    exact (ENNReal.mul_lt_mul_iff_right hFractionPos hFractionFinite).mpr (by norm_num)
  exact (not_lt_of_ge hbad) hgood

/-- Discrete PAC lower half of the list-DS characterization. -/
theorem not_pacListLearnable_of_unbounded_cubes {F : PartialClass X Y} {k : ℕ}
    (hC : ∀ m, HasDefinedCube F k m) : ¬PACListLearnable F k :=
  fun h => not_expectedListLearnable_of_unbounded_cubes hC (pacListLearnable_iff_expected.mp h)


/-- Align fully defined partial traces without requiring the concepts to be
defined off their respective witness supports. -/
theorem HasDefinedCube.align {Z V : Type*} {F : PartialClass X Y} {G : PartialClass Z V}
    {k l q n : ℕ} (hF : HasDefinedCube F k n) (hG : HasDefinedCube G l n)
    (hq : q+1 ≤ (k+1)*(l+1)) : HasDefinedCube (Lists.product F G) q n := by
  obtain ⟨x,W,hW,hF⟩ := hF
  obtain ⟨z,T,hT,hG⟩ := hG
  have hleft : HasDim (W : Set (Fin n → Y)) k n :=
    ⟨Function.Embedding.refl _,W,hW,fun u hu => ⟨u,hu,fun _ => rfl⟩⟩
  have hright : HasDim (T : Set (Fin n → V)) l n :=
    ⟨Function.Embedding.refl _,T,hT,fun u hu => ⟨u,hu,fun _ => rfl⟩⟩
  obtain ⟨a,U,hU,hrep⟩ := hleft.align hright hq
  refine ⟨a.trans (x.prodMap z),U,hU,?_⟩
  intro c hc
  obtain ⟨_,⟨u,hu,v,hv,rfl⟩,hUV⟩ := hrep c hc
  obtain ⟨f,hf,hfU⟩ := hF u hu
  obtain ⟨g,hg,hgV⟩ := hG v hv
  refine ⟨fun p : X × Z => pairLabels (f p.1) (g p.2),⟨f,hf,g,hg,rfl⟩,?_⟩
  intro i
  change pairLabels (f (x (a i).1)) (g (z (a i).2)) = some (c i)
  rw [hfU,hgV,hUV]
  rfl

/-- The pseudocube lower bound in the PAC list direct-sum proof. -/
theorem not_pacListLearnable_product_below_fiber_capacity {Z V : Type*}
    {F : PartialClass X Y} {G : PartialClass Z V} {k l q : ℕ}
    (hF : ∀ n, HasDefinedCube F k n) (hG : ∀ n, HasDefinedCube G l n)
    (hq : q+1 ≤ (k+1)*(l+1)) : ¬PACListLearnable (Lists.product F G) q :=
  not_pacListLearnable_of_unbounded_cubes fun n => (hF n).align (hG n) hq

end LeanPapers.DirectSums.Lists
