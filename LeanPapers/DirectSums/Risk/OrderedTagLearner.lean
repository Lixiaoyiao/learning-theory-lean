import LeanPapers.DirectSums.Risk.JointBorelTagRisk

/-! The product rule in A.5: maximal tags decode all strictly lower tags,
and a single fallback bit is shared by columns at the maximum. -/

open Set MeasureTheory

namespace LeanPapers.DirectSums.Risk

/-- Order and predecessor-bit tests on the observable tag space. The
height is used only in the specification of the tests. -/
structure OrderedTagReader {T H : Type*} [MeasurableSpace T] [LinearOrder H]
    (valid : Set T) (bit : T → Bool) (height : T → H) where
  leTag : T × T → Bool
  predecessorBit : T × T → Bool
  measurable_leTag : Measurable leTag
  measurable_predecessorBit : Measurable predecessorBit
  leTag_spec : ∀ {a b}, a ∈ valid → b ∈ valid → (leTag (a,b) = true ↔ height a ≤ height b)
  predecessorBit_spec : ∀ {a b}, a ∈ valid → b ∈ valid → height b < height a → predecessorBit (a,b) = bit b
  sameHeight : ∀ {a b}, a ∈ valid → b ∈ valid → height a = height b → bit a = bit b

abbrev TagProductData (T : Type*) (r n : ℕ) :=
  LabeledSample (Fin r → Bool) (Fin r → T ⊕ Bool) n × (Fin r → Bool)

namespace OrderedTagReader

variable {T H : Type*} [MeasurableSpace T] [LinearOrder H]
variable {valid : Set T} {bit : T → Bool} {height : T → H}

private def firstMatching {I A : Type*} (pick : I → Bool) (value : I → A) (fallback : A)
    (indices : List I) : A := indices.foldr (fun i a => if pick i then value i else a) fallback

private theorem firstMatching_spec {I A : Type*} (pick : I → Bool) (value : I → A) (fallback c : A)
    (indices : List I) (h : ∀ i ∈ indices, pick i = true → value i = c) :
    firstMatching pick value fallback indices = if ∃ i ∈ indices, pick i = true then c else fallback := by
  classical
  induction indices with
  | nil => simp [firstMatching]
  | cons i indices ih =>
    by_cases hi : pick i = true
    · change (if pick i then value i else firstMatching pick value fallback indices) = _
      rw [if_pos hi,if_pos ⟨i,List.mem_cons_self,hi⟩]
      exact h i List.mem_cons_self hi
    · change (if pick i then value i else firstMatching pick value fallback indices) = _
      rw [if_neg hi,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
      have he : (∃ j ∈ i :: indices, pick j = true) ↔ ∃ j ∈ indices, pick j = true := by
        constructor
        · rintro ⟨j,hj,hp⟩
          exact ⟨j,(List.mem_cons.mp hj).resolve_left (fun hij => hi (hij ▸ hp)),hp⟩
        · rintro ⟨j,hj,hp⟩
          exact ⟨j,List.mem_cons_of_mem _ hj,hp⟩
      simp only [he]

private theorem firstMatching_measurable {I A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    {pick : D → I → Bool} {value : D → I → A} {fallback : D → A}
    (hp : ∀ i, Measurable (fun d => pick d i)) (hv : ∀ i, Measurable (fun d => value d i))
    (hf : Measurable fallback) (indices : List I) :
    Measurable (fun d => firstMatching (pick d) (value d) (fallback d) indices) := by
  induction indices with
  | nil => exact hf
  | cons i indices ih => exact Measurable.ite ((hp i) (measurableSet_singleton true)) (hv i) ih

private def isTag : T ⊕ Bool → Bool := Sum.elim (fun _ => true) (fun _ => false)

private theorem measurable_isTag : Measurable (isTag (T := T)) :=
  measurable_const.sumElim measurable_const

private def columnTag {r n : ℕ} (default : T) (s : TagProductData T r n) (j : Fin r) : T :=
  firstMatching (fun i => isTag ((s.1 i).2 j))
    (fun i => ((s.1 i).2 j).elim id (fun _ => default)) default (List.finRange n)

private theorem columnTag_measurable {r n : ℕ} (default : T) (j : Fin r) :
    Measurable (fun s : TagProductData T r n => columnTag default s j) := by
  have h (i : Fin n) : Measurable (fun s : TagProductData T r n => (s.1 i).2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
  exact firstMatching_measurable (fun i => measurable_isTag.comp (h i))
    (fun i => (measurable_id.sumElim (measurable_const (a := default))).comp (h i)) measurable_const _

variable (R : OrderedTagReader valid bit height)

private def highest {r : ℕ} (tags : Fin (r+1) → T) (indices : List (Fin (r+1))) : T :=
  indices.foldr (fun i a => if R.leTag (a,tags i) then tags i else a) (tags 0)

private theorem highest_measurable {D : Type*} [MeasurableSpace D] {r : ℕ}
    {tags : D → Fin (r+1) → T} (ht : ∀ j, Measurable (fun d => tags d j))
    (indices : List (Fin (r+1))) : Measurable (fun d => R.highest (tags d) indices) := by
  induction indices with
  | nil => exact ht 0
  | cons i indices ih =>
    exact Measurable.ite ((R.measurable_leTag.comp (ih.prodMk (ht i))) (measurableSet_singleton true)) (ht i) ih

private theorem highest_spec {r : ℕ} (tags : Fin (r+1) → T) (ht : ∀ j, tags j ∈ valid)
    (indices : List (Fin (r+1))) :
    (∃ j, R.highest tags indices = tags j) ∧ (∀ j ∈ indices, height (tags j) ≤ height (R.highest tags indices)) := by
  induction indices with
  | nil => exact ⟨⟨0,rfl⟩,by simp⟩
  | cons i indices ih =>
    obtain ⟨⟨j,hj⟩,hmax⟩ := ih
    have hv : R.highest tags indices ∈ valid := hj ▸ ht j
    by_cases hi : R.leTag (R.highest tags indices,tags i) = true
    · have hc : R.highest tags (i :: indices) = tags i := if_pos hi
      refine ⟨⟨i,hc⟩,fun k hk => ?_⟩
      rw [hc]
      rcases List.mem_cons.mp hk with rfl | hk
      · exact le_rfl
      · exact (hmax k hk).trans ((R.leTag_spec hv (ht i)).mp hi)
    · have hc : R.highest tags (i :: indices) = R.highest tags indices := if_neg hi
      refine ⟨⟨j,hc.trans hj⟩,fun k hk => ?_⟩
      rw [hc]
      rcases List.mem_cons.mp hk with rfl | hk
      · exact (lt_of_not_ge (fun he => hi ((R.leTag_spec hv (ht k)).mpr he))).le
      · exact hmax k hk

private def bitValue : T ⊕ Bool → Bool := Sum.elim (fun _ => false) id

private theorem measurable_bitValue : Measurable (bitValue (T := T)) :=
  measurable_const.sumElim measurable_id

private def commonBit {r n : ℕ} (top : T) (tags : Fin r → T) (fallback : Bool)
    (s : TagProductData T r n) : Bool :=
  firstMatching (fun ij : Fin n × Fin r => R.leTag (top,tags ij.2) && !isTag ((s.1 ij.1).2 ij.2))
    (fun ij => bitValue ((s.1 ij.1).2 ij.2)) fallback ((List.finRange n).product (List.finRange r))

private theorem commonBit_measurable {r n : ℕ} {top : TagProductData T r n → T}
    {tags : TagProductData T r n → Fin r → T} (hTop : Measurable top)
    (hTags : ∀ j, Measurable (fun s => tags s j)) (fallback : Bool) :
    Measurable (fun s => R.commonBit (top s) (tags s) fallback s) := by
  have hm (i : Fin n) (j : Fin r) : Measurable (fun s : TagProductData T r n => (s.1 i).2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
  apply firstMatching_measurable _ _ measurable_const
  · intro ij
    exact (measurable_of_countable (fun p : Bool × Bool => p.1 && !p.2)).comp
      ((R.measurable_leTag.comp (hTop.prodMk (hTags ij.2))).prodMk (measurable_isTag.comp (hm ij.1 ij.2)))
  · exact fun ij => measurable_bitValue.comp (hm ij.1 ij.2)

/-- Pick a maximum from a nonempty family by the observable comparison. -/
def topTag {r : ℕ} (tags : Fin (r+1) → T) : T := R.highest tags (List.finRange (r+1))

theorem topTag_spec {r : ℕ} (tags : Fin (r+1) → T) (hv : ∀ j, tags j ∈ valid) :
    (∃ j, R.topTag tags = tags j) ∧ ∀ j, height (tags j) ≤ height (R.topTag tags) := by
  obtain ⟨hm,h⟩ := R.highest_spec tags hv (List.finRange (r+1))
  exact ⟨hm,fun j => h j (List.mem_finRange j)⟩

/-- Predictions use the observed tag itself for the tag input, the
maximal tag's predecessor table for lower columns, and a shared bit for
all columns at the maximum. -/
def productDecision {r n : ℕ} (default : T) (fallback : Bool)
    (s : TagProductData T (r+1) n) (j : Fin (r+1)) : T ⊕ Bool :=
  let tags := columnTag default s
  let top := R.topTag tags
  if s.2 j then
    Sum.inr (if R.leTag (top,tags j) then R.commonBit top tags fallback s else R.predecessorBit (top,tags j))
  else Sum.inl (tags j)

theorem productDecision_measurable {r n : ℕ} (default : T) (fallback : Bool) :
    Measurable (R.productDecision (r := r) (n := n) default fallback) := by
  apply measurable_pi_iff.mpr
  intro j
  let tags (s : TagProductData T (r+1) n) := columnTag default s
  let top (s : TagProductData T (r+1) n) := R.highest (tags s) (List.finRange (r+1))
  have hTags (j) : Measurable (fun s => tags s j) := columnTag_measurable default j
  have hTop : Measurable top := R.highest_measurable hTags _
  have hPair := hTop.prodMk (hTags j)
  have hQuery : Measurable (fun s : TagProductData T (r+1) n => s.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact Measurable.ite (hQuery (measurableSet_singleton true))
    (measurable_inr.comp (Measurable.ite ((R.measurable_leTag.comp hPair) (measurableSet_singleton true))
      (R.commonBit_measurable hTop hTags fallback) (R.measurable_predecessorBit.comp hPair)))
    (measurable_inl.comp (hTags j))

/-- A column outcome consists of its training inputs and one test input. -/
abbrev Outcome (r n : ℕ) := Fin r → (Fin n → Bool) × Bool

def labeledOutcome {r n : ℕ} (bit : T → Bool) (tags : Fin r → T) (x : Outcome r n) :
    TagProductData T r n :=
  ((fun i => ((fun j => (x j).1 i), fun j => twoPointTagTarget bit (tags j) ((x j).1 i))),
   fun j => (x j).2)

def productTarget {r n : ℕ} (bit : T → Bool) (tags : Fin r → T) (x : Outcome r n) (j : Fin r) : T ⊕ Bool :=
  twoPointTagTarget bit (tags j) (x j).2

omit [MeasurableSpace T] in
private theorem columnTag_labeled {r n : ℕ} (default : T) (tags : Fin r → T) (x : Outcome r n)
    (j : Fin r) (hx : ∃ i, (x j).1 i = false) : columnTag default (labeledOutcome bit tags x) j = tags j := by
  obtain ⟨i,hi⟩ := hx
  rw [columnTag,firstMatching_spec (c := tags j)]
  · exact if_pos ⟨i,List.mem_finRange i,by simp [labeledOutcome,hi,twoPointTagTarget,isTag]⟩
  · intro k _ hk
    have hk' : (x j).1 k = false := by
      cases he : (x j).1 k <;> simp_all [labeledOutcome,twoPointTagTarget,isTag]
    simp [labeledOutcome,hk',twoPointTagTarget]

private theorem commonBit_labeled {r n : ℕ} (tags : Fin r → T) (hv : ∀ j, tags j ∈ valid)
    {top : T} (hTop : top ∈ valid) (hmax : ∀ j, height (tags j) ≤ height top)
    (fallback : Bool) (x : Outcome r n) :
    R.commonBit top tags fallback (labeledOutcome bit tags x) =
      if ∃ j i, height (tags j) = height top ∧ (x j).1 i = true then bit top else fallback := by
  classical
  have hp (j) : R.leTag (top,tags j) = true ↔ height (tags j) = height top :=
    (R.leTag_spec hTop (hv j)).trans ⟨fun h => le_antisymm (hmax j) h,fun h => h.ge⟩
  rw [commonBit,firstMatching_spec (c := bit top)]
  · have hTest (i j) : (!isTag (((labeledOutcome bit tags x).1 i).2 j)) = true ↔ (x j).1 i = true := by
      cases he : (x j).1 i <;> simp [labeledOutcome,he,twoPointTagTarget,isTag]
    have he : (∃ ij ∈ (List.finRange n).product (List.finRange r),
        (R.leTag (top,tags ij.2) && !isTag (((labeledOutcome bit tags x).1 ij.1).2 ij.2)) = true) ↔
        (∃ j i, height (tags j) = height top ∧ (x j).1 i = true) := by
      constructor
      · rintro ⟨⟨i,j⟩,_,h⟩
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
        exact ⟨j,i,(hp j).mp ha,(hTest i j).mp hb⟩
      · rintro ⟨j,i,h,hx⟩
        exact ⟨(i,j),List.mem_product.mpr ⟨List.mem_finRange i,List.mem_finRange j⟩,
          Bool.and_eq_true_iff.mpr ⟨(hp j).mpr h,(hTest i j).mpr hx⟩⟩
    simp only [he]
  · rintro ⟨i,j⟩ _ hh
    obtain ⟨hc,hs⟩ := Bool.and_eq_true_iff.mp hh
    have hx : (x j).1 i = true := by
      cases he : (x j).1 i <;> simp_all [labeledOutcome,twoPointTagTarget,isTag]
    simpa [labeledOutcome,hx,twoPointTagTarget,bitValue] using R.sameHeight (hv j) hTop ((hp j).mp hc)

/-- Correctness on a transcript where every column exposed its tag. The only
error left can occur on maximal columns, and it uses one shared bit. -/
theorem productDecision_labeled {r n : ℕ} (default : T) (fallback : Bool)
    (tags : Fin (r+1) → T) (hv : ∀ j, tags j ∈ valid) (x : Outcome (r+1) n)
    (hObs : ∀ j, ∃ i, (x j).1 i = false) :
    let top := R.topTag tags
    let shared := if ∃ j i, height (tags j) = height top ∧ (x j).1 i = true then bit top else fallback
    ∀ j, R.productDecision default fallback (labeledOutcome bit tags x) j =
      if height (tags j) = height top ∧ (x j).2 = true then Sum.inr shared else productTarget bit tags x j := by
  classical
  have hTags : columnTag default (labeledOutcome bit tags x) = tags :=
    funext (fun j => columnTag_labeled default tags x j (hObs j))
  obtain ⟨⟨i,hi⟩,hm⟩ := R.topTag_spec tags hv
  have hTop : R.topTag tags ∈ valid := by rw [hi]; exact hv i
  dsimp only
  intro j
  unfold productDecision
  dsimp only
  rw [hTags]
  change (if (x j).2 then _ else _) = _
  cases hx : (x j).2 with
  | false => simp [hx,productTarget,twoPointTagTarget]
  | true =>
    by_cases he : height (tags j) = height (R.topTag tags)
    · have hL := (R.leTag_spec hTop (hv j)).mpr he.ge
      simp [he,hL,R.commonBit_labeled tags hv hTop hm fallback x]
    · have hlt := lt_of_le_of_ne (hm j) he
      have hL : R.leTag (R.topTag tags,tags j) ≠ true :=
        fun hl => he (le_antisymm (hm j) ((R.leTag_spec hTop (hv j)).mp hl))
      simp [hx,he,hL,productTarget,twoPointTagTarget,R.predecessorBit_spec hTop (hv j) hlt]

end OrderedTagReader
end LeanPapers.DirectSums.Risk
