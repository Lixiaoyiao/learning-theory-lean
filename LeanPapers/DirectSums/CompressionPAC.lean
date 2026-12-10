import LeanPapers.DirectSums.ListPACCharacterization
import Mathlib.Analysis.SpecificLimits.Normed

/-! Discrete generalization of a constant-record list compression scheme. -/

namespace LeanPapers.DirectSums.Lists

open scoped BigOperators ENNReal
open DS

universe u v
variable {X : Type u} {Y : Type v}

noncomputable section

private abbrev Menu := X → Finset Y

private def fitIndicator (L : Menu (X := X) (Y := Y)) (r : X × Y) : ℝ≥0∞ := by
  classical
  exact if r.2 ∈ L r.1 then 1 else 0

private def menuError (p : PMF (X × Y)) (L : Menu (X := X) (Y := Y)) : ℝ≥0∞ :=
  populationListError p (fun _ => L) []

private theorem fit_mean_le {p : PMF (X × Y)} {L : Menu (X := X) (Y := Y)} {ε : ℝ≥0∞}
    (h : ε < menuError p L) : expectation p (fitIndicator L) ≤ 1-ε := by
  classical
  have hsum : (1 : ℝ≥0∞) = menuError p L + expectation p (fitIndicator L) := by
    rw [menuError,populationListError,← expectation_add]
    calc
      1 = expectation p (fun _ => 1) := (expectation_const _ _).symm
      _ = _ := by
        congr 1
        funext r
        by_cases hr : r.2 ∈ L r.1 <;> simp [predictionError,fitIndicator,hr]
  rw [← ENNReal.sub_eq_of_eq_add_rev' (by norm_num) hsum]
  exact tsub_le_tsub_left h.le _

private def testedBad {n : ℕ}
    (p : PMF (X × Y)) (L : (Fin n → X × Y) → Menu (X := X) (Y := Y))
    (J : Finset (Fin n)) (ε : ℝ≥0∞) (s : Fin n → X × Y) : ℝ≥0∞ := by
  classical
  exact if ε < menuError p (L s) ∧ ∀ i ∈ J, (s i).2 ∈ L s (s i).1 then 1 else 0

private theorem expectation_split {R : Type*} {n : ℕ} (p : PMF R) (i : Fin (n+1))
    (E : (Fin (n+1) → R) → ℝ≥0∞) :
    expectation (indexedLaw p (n+1)) E =
      expectation (indexedLaw p n) (fun z => expectation p (fun a => E (i.insertNth a z))) := by
  let g (z : (Fin n → R) × R) := E (i.insertNth z.2 z.1)
  have he : g ∘ splitRecord i = E := by
    funext a
    change E (i.insertNth (a i) (i.removeNth a)) = E a
    rw [Fin.insertNth_self_removeNth]
  calc
    _ = expectation ((indexedLaw p (n+1)).map (splitRecord i)) g := by
      rw [expectation_map,he]
    _ = _ := by
      rw [indexedLaw_split_tuple,expectation_bind]
      simp only [expectation_map,Function.comp_def,g]

/-- Passing independent held-out records while retaining a true error
larger than `ε` has probability at most `(1-ε)^(card J)`. -/
private theorem testedBad_mean_le {n : ℕ}
    (p : PMF (X × Y)) (L : (Fin (n+1) → X × Y) → Menu (X := X) (Y := Y))
    (J : Finset (Fin (n+1))) (ε : ℝ≥0∞)
    (hIndep : ∀ i ∈ J, ∀ a b, SameOff i a b → L a = L b) :
    expectation (indexedLaw p (n+1)) (testedBad p L J ε) ≤ (1-ε)^J.card := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have hb := (expectation_mono (indexedLaw p (n+1))
      (f := testedBad p L ∅ ε) (g := fun _ => 1) (fun a => by
        unfold testedBad
        split <;> simp)).trans_eq (expectation_const _ _)
    simpa using hb
  | insert i J hi ih =>
    have hJ := ih (fun j hj => hIndep j (Finset.mem_insert_of_mem hj))
    obtain ⟨baseline,_⟩ := p.support_nonempty
    let put (a : Fin n → X × Y) (r : X × Y) : Fin (n+1) → X × Y := i.insertNth r a
    have hsame (a : Fin n → X × Y) (r : X × Y) : SameOff i (put a r) (put a baseline) := by
      intro j hj
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
      simp [put,Fin.insertNth_apply_succAbove]
    have hL (a : Fin n → X × Y) (r : X × Y) : L (put a r) = L (put a baseline) :=
      hIndep i (Finset.mem_insert_self _ _) _ _ (hsame a r)
    have hfitJ (a : Fin n → X × Y) (r : X × Y) :
        (∀ j ∈ J, (put a r j).2 ∈ L (put a r) (put a r j).1) ↔
          (∀ j ∈ J, (put a baseline j).2 ∈ L (put a baseline) (put a baseline j).1) := by
      rw [hL a r]
      constructor <;> intro h j hj
      · simpa only [hsame a r j (fun he => hi (he ▸ hj))] using h j hj
      · rw [hsame a r j (fun he => hi (he ▸ hj))]
        exact h j hj
    have hrest (a : Fin n → X × Y) (r : X × Y) :
        testedBad p L J ε (put a r) = testedBad p L J ε (put a baseline) := by
      unfold testedBad
      exact if_congr (and_congr (by rw [hL a r]) (hfitJ a r)) rfl rfl
    have hnew (a : Fin n → X × Y) (r : X × Y) :
        testedBad p L (insert i J) ε (put a r) =
          testedBad p L J ε (put a baseline) * fitIndicator (L (put a baseline)) r := by
      have hrel : (∀ j ∈ insert i J, (put a r j).2 ∈ L (put a r) (put a r j).1) ↔
          r.2 ∈ L (put a baseline) r.1 ∧
            (∀ j ∈ J, (put a baseline j).2 ∈ L (put a baseline) (put a baseline j).1) := by
        rw [Finset.forall_mem_insert, hfitJ]
        simp [put,hL]
      unfold testedBad fitIndicator
      rw [if_congr (and_congr (by rw [hL a r]) hrel) rfl rfl]
      by_cases hb : ε < menuError p (L (put a baseline)) ∧
          ∀ j ∈ J, (put a baseline j).2 ∈ L (put a baseline) (put a baseline j).1
      · rw [if_pos hb,one_mul]
        by_cases hr : r.2 ∈ L (put a baseline) r.1
        · rw [if_pos ⟨hb.1,hr,hb.2⟩,if_pos hr]
        · rw [if_neg (fun h => hr h.2.1),if_neg hr]
      · have hfalse : ¬(ε < menuError p (L (put a baseline)) ∧
            r.2 ∈ L (put a baseline) r.1 ∧
            ∀ j ∈ J, (put a baseline j).2 ∈ L (put a baseline) (put a baseline j).1) :=
          fun h => hb ⟨h.1,h.2.2⟩
        rw [if_neg hfalse,if_neg hb,zero_mul]
    have hTest (a : Fin n → X × Y) :
        expectation p (fun r => testedBad p L (insert i J) ε (put a r)) ≤
          (1-ε) * testedBad p L J ε (put a baseline) := by
      simp_rw [hnew]
      rw [expectation_mul]
      by_cases hb : ε < menuError p (L (put a baseline)) ∧
          ∀ j ∈ J, (put a baseline j).2 ∈ L (put a baseline) (put a baseline j).1
      · unfold testedBad
        rw [if_pos hb,one_mul,mul_one]
        exact fit_mean_le hb.1
      · simp [testedBad,hb]
    have hOld : expectation (indexedLaw p (n+1)) (testedBad p L J ε) =
        expectation (indexedLaw p n) (fun a => testedBad p L J ε (put a baseline)) := by
      rw [expectation_split p i]
      congr 1
      funext a
      change expectation p (fun r => testedBad p L J ε (put a r)) =
        testedBad p L J ε (put a baseline)
      simp only [hrest,expectation_const]
    calc
      expectation (indexedLaw p (n+1)) (testedBad p L (insert i J) ε) =
          expectation (indexedLaw p n)
            (fun a => expectation p (fun r => testedBad p L (insert i J) ε (put a r))) :=
        expectation_split p i _
      _ ≤ expectation (indexedLaw p n)
            (fun a => (1-ε)*testedBad p L J ε (put a baseline)) :=
        expectation_mono _ hTest
      _ = (1-ε) * expectation (indexedLaw p (n+1)) (testedBad p L J ε) := by
        rw [expectation_mul,← hOld]
      _ ≤ (1-ε) * (1-ε)^J.card := mul_le_mul_right hJ _
      _ = (1-ε)^(insert i J).card := by
        rw [Finset.card_insert_of_notMem hi,pow_succ',mul_comm]


private abbrev CompressionCode (State : Type) (d n : ℕ) :=
  Σ l : Fin (d+1), (Fin l.val → Fin n) × State

private def menuForCode {F : PartialClass X Y} {w n : ℕ} (C : Scheme F w)
    (code : CompressionCode C.State C.budget n) (a : Fin n → X × Y) : Menu (X := X) (Y := Y) :=
  C.decode (List.ofFn (fun i => a (code.2.1 i))) code.2.2

private def validCompressionCode {F : PartialClass X Y} {w n : ℕ} (C : Scheme F w)
    (a : Fin n → X × Y) (code : CompressionCode C.State C.budget n) : Prop :=
  ∀ i, (a i).2 ∈ menuForCode C code a (a i).1

private def chooseCompressionMenu {F : PartialClass X Y} {w n : ℕ} (C : Scheme F w)
    (a : Fin n → X × Y) : Menu (X := X) (Y := Y) := by
  classical
  exact if ha : ∃ code, validCompressionCode C a code
    then menuForCode C (Classical.choose ha) a else fun _ => ∅

private theorem exists_valid_compressionCode {F : PartialClass X Y} {w n : ℕ}
    (C : Scheme F w) (p : PMF (X × Y)) (hp : RealizablePMF F p) {a : Fin n → X × Y}
    (ha : a ∈ (indexedLaw p n).support) :
    ∃ code, validCompressionCode C a code := by
  classical
  let S := Finset.univ.image a
  obtain ⟨f,hF,hFit⟩ := hp
  have hS : Represents F S := by
    refine ⟨f,hF,?_⟩
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    exact hFit _ (indexedLaw_support p ha i)
  obtain ⟨M,s,hLen,hRecords,hDecode⟩ := C.consistent S hS
  have he (i : Fin M.length) : ∃ j : Fin n, a j = M.get i := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hRecords _ (List.get_mem M i))
    exact ⟨j,hj⟩
  choose positions hpositions using he
  let code : CompressionCode C.State C.budget n := ⟨⟨M.length,by omega⟩,positions,s⟩
  have hM : List.ofFn (fun i : Fin M.length => a (positions i)) = M := by
    simp_rw [hpositions,List.ofFn_get]
  refine ⟨code,fun i => ?_⟩
  change (a i).2 ∈ C.decode (List.ofFn (fun j : Fin M.length => a (positions j))) s (a i).1
  rw [hM]
  exact hDecode _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem card_compressionCode_le {State : Type} [Fintype State] (d n : ℕ)
    (hn : 1 ≤ n) :
    Fintype.card (CompressionCode State d n) ≤ (d+1)*Fintype.card State*n^d := by
  classical
  simp only [CompressionCode,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  calc
    (∑ l : Fin (d+1), n ^ l.val * Fintype.card State) ≤
        ∑ _l : Fin (d+1), n^d * Fintype.card State :=
      Finset.sum_le_sum (fun l _ => Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ l.isLt)))
    _ = _ := by simp [mul_left_comm,mul_comm,mul_assoc]

private theorem complement_code_large {State : Type} {d n : ℕ}
    (c : CompressionCode State d n) :
    n-d ≤ ((Finset.univ : Finset (Fin n)) \ Finset.univ.image c.2.1).card := by
  classical
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have hc : (Finset.univ.image c.2.1).card ≤ c.1.val := by
    exact Finset.card_image_le.trans_eq (by simp)
  omega

private theorem code_mean_bound {F : PartialClass X Y} {w n : ℕ}
    (C : Scheme F w) (p : PMF (X × Y)) (ε : ℝ≥0∞)
    (code : CompressionCode C.State C.budget (n+1)) :
    expectation (indexedLaw p (n+1))
        (testedBad p (menuForCode C code) (Finset.univ \ Finset.univ.image code.2.1) ε) ≤
      (1-ε)^(n+1-C.budget) := by
  classical
  apply (testedBad_mean_le p (menuForCode C code)
    (Finset.univ \ Finset.univ.image code.2.1) ε ?_).trans
    (pow_le_pow_of_le_one (zero_le _) (tsub_le_self) (complement_code_large code))
  intro i hi a b hSame
  unfold menuForCode
  congr 2
  funext j
  exact hSame _ (by
    intro he
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he⟩))

theorem Scheme.compression_error_tail {F : PartialClass X Y} {w n : ℕ}
    (C : Scheme F w) (p : PMF (X × Y)) (hp : RealizablePMF F p)
    (ε : ℝ≥0∞) :
    expectation (indexedLaw p (n+1))
      (fun a => badEventIndicator p (fun _ => chooseCompressionMenu C a) ε []) ≤
      ((C.budget+1 : ℕ) * Nat.card C.State * (n+1)^C.budget : ℕ) *
        (1-ε)^(n+1-C.budget) := by
  classical
  letI := C.finiteState
  letI := Fintype.ofFinite C.State
  let Code := CompressionCode C.State C.budget (n+1)
  let bad (c : Code) := testedBad p (menuForCode C c)
    (Finset.univ \ Finset.univ.image c.2.1) ε
  calc
    _ ≤ expectation (indexedLaw p (n+1)) (fun a => ∑ c : Code, bad c a) := by
      apply expectation_mono_on_support
      intro a ha
      by_cases hε : ε < populationListError p (fun _ => chooseCompressionMenu C a) []
      · obtain h := exists_valid_compressionCode C p hp ha
        let c := Classical.choose h
        have hc := Classical.choose_spec h
        have hmenu : chooseCompressionMenu C a = menuForCode C c a := by
          simp [chooseCompressionMenu,h,c]
        have hb : bad c a = 1 := by
          have hpop : ε < menuError p (menuForCode C c a) := by
            simpa only [hmenu] using hε
          have htest : ∀ i ∈ Finset.univ \ Finset.univ.image c.2.1,
              (a i).2 ∈ menuForCode C c a (a i).1 := fun i _ => hc i
          exact if_pos ⟨hpop,htest⟩
        rw [badEventIndicator,if_pos hε,← hb]
        exact Finset.single_le_sum (fun j _ => zero_le (bad j a)) (Finset.mem_univ c)
      · simp [badEventIndicator,hε]
    _ = ∑ c : Code, expectation (indexedLaw p (n+1)) (bad c) :=
      expectation_sum _ Finset.univ _
    _ ≤ ∑ _c : Code, (1-ε)^(n+1-C.budget) := by
      apply Finset.sum_le_sum
      intro c _
      exact code_mean_bound C p ε c
    _ ≤ _ := by
      have hc := card_compressionCode_le (State := C.State) C.budget (n+1) (by omega)
      rw [Nat.card_eq_fintype_card]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul' (by exact_mod_cast hc) le_rfl

open Filter Topology in
private theorem compression_tail_eventually_small (c d : ℕ)
    {ε δ : ℝ≥0∞} (hε : 0 < ε) (hε₁ : ε < 1) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, (c * (n+1)^d : ℕ) * (1-ε)^(n+1-d) ≤ δ := by
  by_cases hδtop : δ = ⊤
  · exact ⟨0,fun _ _ => hδtop ▸ le_top⟩
  let r : ℝ := (1-ε).toReal
  have hrfin : (1-ε : ℝ≥0∞) ≠ ⊤ := ne_of_lt (tsub_le_self.trans_lt (by simp))
  have hr0 : 0 < r := ENNReal.toReal_pos (pos_iff_ne_zero.mp (tsub_pos_of_lt hε₁)) hrfin
  have hr1 : r < 1 := by
    simpa [r] using (ENNReal.toReal_lt_toReal hrfin ENNReal.one_ne_top).mpr
      (ENNReal.sub_lt_self ENNReal.one_ne_top (by norm_num) hε.ne')
  have hδpos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
  let K : ℝ := c / r^d
  have ht : Tendsto (fun m : ℕ => (m : ℝ)^d * r^m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one _ hr0.le hr1
  have hK : Tendsto (fun m : ℕ => K * ((m : ℝ)^d * r^m)) atTop (𝓝 0) := by
    simpa using ht.const_mul K
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hK.eventually (gt_mem_nhds hδpos))
  refine ⟨max d N,fun n hn => ?_⟩
  have hdn : d ≤ n+1 := (le_max_left _ _).trans (hn.trans (Nat.le_succ n))
  have hNn : N ≤ n+1 := (le_max_right _ _).trans (hn.trans (Nat.le_succ n))
  have h := hN (n+1) hNn
  have hrpow : r^(n+1-d) * r^d = r^(n+1) := by rw [← pow_add,Nat.sub_add_cancel hdn]
  have hrpow₀ : r^d ≠ 0 := pow_ne_zero _ hr0.ne'
  have he : (c : ℝ) * ((n+1 : ℕ) : ℝ)^d * r^(n+1-d) =
      K * (((n+1 : ℕ) : ℝ)^d * r^(n+1)) := by
    rw [← hrpow]
    unfold K
    field_simp
  apply (ENNReal.toReal_le_toReal (by finiteness) hδtop).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,Nat.cast_mul,Nat.cast_pow]
  change (c : ℝ) * ((n+1 : ℕ) : ℝ)^d * r^(n+1-d) ≤ δ.toReal
  rw [he]
  exact h.le

/-- A constant-record decoder gives a PAC learner of the same list width. -/
theorem Scheme.pacListLearnable {F : PartialClass X Y} {w : ℕ} (C : Scheme F w) :
    PACListLearnable F w := by
  classical
  intro ε δ hε hδ
  by_cases hε₁ : ε < 1
  · obtain ⟨N,hN⟩ := compression_tail_eventually_small
      ((C.budget+1)*Nat.card C.State) C.budget hε hε₁ hδ
    refine ⟨N+1,fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      let A : ListPredictor X Y := fun s =>
        if hs : s.length = n+1 then
          chooseCompressionMenu C (fun i => s.get (i.cast hs.symm))
        else fun _ => ∅
      refine ⟨A,fun s x => ?_,fun p hp => ?_⟩
      · unfold A
        split
        · unfold chooseCompressionMenu
          split
          · exact C.card_decode _ _ _
          · simp
        · simp
      · have hA (a : Fin (n+1) → X × Y) :
            A (List.ofFn a) = chooseCompressionMenu C a := by
          unfold A
          rw [dif_pos (List.length_ofFn)]
          congr 1
          funext i
          rw [List.get_ofFn,Fin.cast_cast,Fin.cast_eq_self]
        rw [failureProbability,← indexedLaw_ofFn p (n+1),expectation_map]
        have hbad (a : Fin (n+1) → X × Y) :
            badEventIndicator p A ε (List.ofFn a) =
              badEventIndicator p (fun _ => chooseCompressionMenu C a) ε [] := by
          unfold badEventIndicator
          apply if_congr (Q := ε < populationListError p (fun _ => chooseCompressionMenu C a) [])
          · simp only [populationListError,predictionError,hA]
          · rfl
          · rfl
        simp only [Function.comp_def,hbad]
        exact (C.compression_error_tail p hp ε).trans (hN n (by omega))
  · refine ⟨0,fun n _ => ⟨fun _ _ => ∅,by simp,?_⟩⟩
    intro p _
    unfold failureProbability
    have hzero (s : List (X × Y)) : badEventIndicator p (fun _ _ => ∅) ε s = 0 := by
      apply if_neg
      exact fun h => hε₁ (h.trans_le (populationListError_le_one _ _ _))
    rw [funext hzero,expectation_const]
    exact zero_le _

theorem Compressible.pacListLearnable {F : PartialClass X Y} {w : ℕ} (h : Compressible F w) :
    PACListLearnable F w := h.elim Scheme.pacListLearnable

/-- The least positive compression width, with infinity if no finite width suffices. -/
noncomputable def compressionWidth (F : PartialClass X Y) : ℕ∞ := by
  classical
  exact if h : ∃ k, 0 < k ∧ Compressible F k then (Nat.find h : ℕ) else ⊤

theorem compressionWidth_eq_of_exact {F : PartialClass X Y} {w : ℕ} (h : ExactCompression F w) :
    compressionWidth F = (w : ℕ∞) := by
  classical
  obtain ⟨hw,hC,hmin⟩ := h
  let hEx : ∃ k, 0 < k ∧ Compressible F k := ⟨w,hw,hC⟩
  have he : Nat.find hEx = w := le_antisymm (Nat.find_min' hEx ⟨hw,hC⟩)
    (hmin _ (Nat.find_spec hEx).1 (Nat.find_spec hEx).2)
  simp [compressionWidth,hEx,he]

theorem Compressible.pacListWidth_le {F : PartialClass X Y} {w : ℕ}
    (h : Compressible F w) (hw : 0 < w) : pacListWidth F ≤ (w : ℕ∞) := by
  classical
  have he : ∃ k, 0 < k ∧ PACListLearnable F k := ⟨w,hw,h.pacListLearnable⟩
  unfold pacListWidth
  rw [dif_pos he]
  exact_mod_cast Nat.find_min' he (And.intro hw h.pacListLearnable)

/-- The PAC width never exceeds the compression width in the discrete iid model. -/
theorem pacListWidth_le_compressionWidth (F : PartialClass X Y) :
    pacListWidth F ≤ compressionWidth F := by
  classical
  unfold compressionWidth
  split
  · rename_i he
    exact (Nat.find_spec he).2.pacListWidth_le (Nat.find_spec he).1
  · exact le_top

theorem ExactCompression.pacListWidth_le {F : PartialClass X Y} {w : ℕ} (h : ExactCompression F w) :
    pacListWidth F ≤ (w : ℕ∞) := h.2.1.pacListWidth_le h.1


theorem one_le_compressionWidth (F : PartialClass X Y) : 1 ≤ compressionWidth F :=
  (one_le_pacListWidth F).trans (pacListWidth_le_compressionWidth F)

theorem Compressible.compressionWidth_le {F : PartialClass X Y} {w : ℕ}
    (h : Compressible F w) (hw : 0 < w) : compressionWidth F ≤ (w : ℕ∞) := by
  classical
  have he : ∃ k, 0 < k ∧ Compressible F k := ⟨w,hw,h⟩
  unfold compressionWidth
  rw [dif_pos he]
  exact_mod_cast Nat.find_min' he (And.intro hw h)

variable {Z : Type*} {V : Type*}

/-- The numerical compression bounds, including the infinite-width convention. -/
theorem compressionWidth_product_bounds {F : PartialClass X Y} {G : PartialClass Z V}
    (hFn : Nondegenerate F) (hGn : Nondegenerate G) :
    max (compressionWidth F) (compressionWidth G) ≤ compressionWidth (product F G) ∧
      compressionWidth (product F G) ≤ compressionWidth F * compressionWidth G := by
  classical
  obtain ⟨f,hf,x,y,hy⟩ := hFn
  obtain ⟨g,hg,z,v,hv⟩ := hGn
  constructor
  · conv_rhs => rw [compressionWidth]
    split
    · rename_i h
      obtain ⟨hpos,hC⟩ := Nat.find_spec h
      exact max_le ((compressible_projectLeft hg hv hC).compressionWidth_le hpos)
        ((compressible_projectRight hf hy hC).compressionWidth_le hpos)
    · exact le_top
  · by_cases hF : ∃ k, 0 < k ∧ Compressible F k
    · by_cases hG : ∃ k, 0 < k ∧ Compressible G k
      · have h := compressible_product (Nat.find_spec hF).2 (Nat.find_spec hG).2
        rw [show compressionWidth F = (Nat.find hF : ℕ) by simp [compressionWidth,hF],
          show compressionWidth G = (Nat.find hG : ℕ) by simp [compressionWidth,hG],← Nat.cast_mul]
        exact h.compressionWidth_le (Nat.mul_pos (Nat.find_spec hF).1 (Nat.find_spec hG).1)
      · rw [show compressionWidth G = ⊤ by simp [compressionWidth,hG],
          ENat.mul_top (ENat.one_le_iff_ne_zero.mp (one_le_compressionWidth F))]
        exact le_top
    · rw [show compressionWidth F = ⊤ by simp [compressionWidth,hF],
        ENat.top_mul (ENat.one_le_iff_ne_zero.mp (one_le_compressionWidth G))]
      exact le_top

/-- A factor of compression width one leaves the other compression width intact. -/
theorem compressionWidth_product_of_left_one {F : PartialClass X Y} {G : PartialClass Z V}
    (hFn : Nondegenerate F) (hGn : Nondegenerate G) (hF : compressionWidth F = 1) :
    compressionWidth (product F G) = compressionWidth G := by
  obtain ⟨hl,hu⟩ := compressionWidth_product_bounds hFn hGn
  rw [hF,one_mul] at hu
  exact le_antisymm hu ((le_max_right _ _).trans hl)

/-- When both factors attain their compression widths in PAC learning, the
compression width of their product is also multiplicative. -/
theorem compressionWidth_product_of_eq_pac {F : PartialClass X Y} {G : PartialClass Z V}
    (hFn : Nondegenerate F) (hGn : Nondegenerate G)
    (hF : pacListWidth F = compressionWidth F) (hG : pacListWidth G = compressionWidth G) :
    compressionWidth (product F G) = compressionWidth F * compressionWidth G := by
  have hl := pacListWidth_le_compressionWidth (product F G)
  rw [pacListWidth_product hFn hGn,hF,hG] at hl
  exact le_antisymm (compressionWidth_product_bounds hFn hGn).2 hl

end
end LeanPapers.DirectSums.Lists
