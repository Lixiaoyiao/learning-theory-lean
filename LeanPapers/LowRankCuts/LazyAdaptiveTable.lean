import LeanPapers.LowRankCuts.AdaptiveTableFiber
import LeanPapers.LowRankCuts.Sampling

/-! Lazy sampling of a random truth table along a finite adaptive query run. -/

namespace LeanPapers.LowRankCuts.AdaptiveTable

open scoped Classical BigOperators

variable {Ω : Type*} [DecidableEq Ω]

/-- A lookup in the finite table of previously drawn answers. -/
def cacheLookup (x : Ω) : List (Ω × Bool) → Option Bool
  | [] => none
  | (key,value) :: rest => if x = key then some value else cacheLookup x rest

structure LazyState (Ω : Type*) where
  record : List Bool
  entries : List (Ω × Bool)

/-- The supplied draw is used only for a previously unseen table key. -/
def lazyStep (next : QueryRule Ω) (draw : Ω → Bool) (state : LazyState Ω) : LazyState Ω :=
  match next state.record with
  | .inl b => ⟨b::state.record,state.entries⟩
  | .inr x =>
    match cacheLookup x state.entries with
    | some b => ⟨b::state.record,state.entries⟩
    | none => ⟨draw x::state.record,(x,draw x)::state.entries⟩

/-- Draws are indexed by the query round. Values at fixed branches or
repeated keys are unused. -/
def lazyReplay (next : QueryRule Ω) (draw : ℕ → Ω → Bool) : ℕ → LazyState Ω
  | 0 => ⟨[],[]⟩
  | q+1 => lazyStep next (draw q) (lazyReplay next draw q)

private theorem lazyStep_tail (next : QueryRule Ω) (draw : Ω → Bool) (s : LazyState Ω) :
    (lazyStep next draw s).record.tail = s.record := by
  unfold lazyStep
  split
  · rfl
  · split <;> rfl

private theorem lazyStep_eq_of_record_eq (next : QueryRule Ω) (draw draw' : Ω → Bool)
    (s : LazyState Ω) (h : (lazyStep next draw s).record = (lazyStep next draw' s).record) :
    lazyStep next draw s = lazyStep next draw' s := by
  unfold lazyStep at h ⊢
  cases hn : next s.record with
  | inl b => rfl
  | inr x =>
    cases hk : cacheLookup x s.entries with
    | some b => simp only [hk]
    | none =>
      simp only [hn,hk,List.cons.injEq,and_true] at h
      simp only [hk,h]

private theorem lazyReplay_eq_of_record_eq (next : QueryRule Ω) (draw draw' : ℕ → Ω → Bool)
    (q : ℕ) (h : (lazyReplay next draw q).record = (lazyReplay next draw' q).record) :
    lazyReplay next draw q = lazyReplay next draw' q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [lazyReplay] at h ⊢
    have ht := congrArg List.tail h
    simp only [lazyStep_tail] at ht
    rw [ih ht] at h ⊢
    exact lazyStep_eq_of_record_eq next _ _ _ h

/-- Using a fixed oracle for fresh draws yields exactly the eager transcript.
The lazy cache has a known value precisely at the queried table keys. -/
theorem lazyReplay_fixed_table_invariant (next : QueryRule Ω) (table : Cube Ω) (q : ℕ) :
    let s := lazyReplay next (fun _ => table) q
    s.record = history next table q ∧
      ∀ x, cacheLookup x s.entries =
        if x ∈ seen next table q then some (table x) else none := by
  induction q with
  | zero => simp [lazyReplay,history,seen,cacheLookup]
  | succ q ih =>
    obtain ⟨hRecord,hCache⟩ := ih
    cases hNext : next (history next table q) with
    | inl b =>
      simpa only [lazyReplay,lazyStep,hRecord,hNext,history,seen,answer,Sum.elim_inl,id_eq,true_and] using hCache
    | inr x =>
      by_cases hx : x ∈ seen next table q
      · simpa only [lazyReplay,lazyStep,hRecord,hNext,hCache,if_pos hx,history,seen,answer,
          Sum.elim_inr,Finset.insert_eq_of_mem hx,true_and] using hCache
      · simp only [lazyReplay,lazyStep,hRecord,hNext,hCache,if_neg hx,history,seen,answer,
          Sum.elim_inr,true_and]
        intro y
        by_cases hy : y = x
        · subst y
          simp [cacheLookup]
        · simp [cacheLookup,hy,hCache,Finset.mem_insert]

private theorem step_record_iff (next : QueryRule Ω) (table : Cube Ω) (q : ℕ)
    (draw : Ω → Bool) :
    (lazyStep next draw (lazyReplay next (fun _ => table) q)).record = history next table (q+1) ↔
      ∀ x, next (history next table q) = Sum.inr x → x ∉ seen next table q → draw x = table x := by
  obtain ⟨hRecord,hCache⟩ := lazyReplay_fixed_table_invariant next table q
  cases h : next (history next table q) with
  | inl b => simp [lazyStep,hRecord,h,history,answer]
  | inr x =>
    by_cases hx : x ∈ seen next table q
    · simp [lazyStep,hRecord,h,hCache,hx,history,answer]
    · simp [lazyStep,hRecord,h,hCache,hx,history,answer]

/-- A fixed history constrains exactly the draws made at new table keys. -/
theorem lazyReplay_record_eq_iff (next : QueryRule Ω) (table : Cube Ω)
    (draw : ℕ → Ω → Bool) (q : ℕ) :
    (lazyReplay next draw q).record = history next table q ↔
      ∀ j < q, ∀ x, next (history next table j) = Sum.inr x →
        x ∉ seen next table j → draw j x = table x := by
  induction q with
  | zero => simp [lazyReplay,history]
  | succ q ih =>
    constructor
    · intro h j hj x hq hx
      have hPrev : (lazyReplay next draw q).record = history next table q := by
        simpa only [lazyReplay,lazyStep_tail,history,List.tail_cons] using congrArg List.tail h
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | he
      · exact (ih.mp hPrev) _ hlt _ hq hx
      · subst j
        have heCache := lazyReplay_eq_of_record_eq next draw (fun _ => table) q
          (hPrev.trans (lazyReplay_fixed_table_invariant next table q).1.symm)
        rw [lazyReplay,heCache] at h
        exact (step_record_iff next table q (draw q)).mp h x hq hx
    · intro h
      have hPrev := ih.mpr (fun j hj => h j (Nat.lt_succ_of_lt hj))
      have heCache := lazyReplay_eq_of_record_eq next draw (fun _ => table) q
        (hPrev.trans (lazyReplay_fixed_table_invariant next table q).1.symm)
      rw [lazyReplay,heCache]
      exact (step_record_iff next table q (draw q)).mpr (h q (Nat.lt_succ_self _))


private theorem lazyStep_preserves_lookup (next : QueryRule Ω) (draw : Ω → Bool) (s : LazyState Ω)
    {x : Ω} {b : Bool} (hx : cacheLookup x s.entries = some b) :
    cacheLookup x (lazyStep next draw s).entries = some b := by
  cases h : next s.record with
  | inl c => simp only [lazyStep,h,hx]
  | inr y =>
    cases hOld : cacheLookup y s.entries with
    | some c => simp only [lazyStep,h,hOld,hx]
    | none =>
      have hne : x ≠ y := by
        intro he
        subst y
        rw [hx] at hOld
        contradiction
      simp only [lazyStep,h,hOld,cacheLookup,if_neg hne,hx]

private theorem lazyReplay_record_of_final_cache (next : QueryRule Ω) (draw : ℕ → Ω → Bool)
    (table : Cube Ω) (q : ℕ)
    (hCache : ∀ x b, cacheLookup x (lazyReplay next draw q).entries = some b → table x = b) :
    (lazyReplay next draw q).record = history next table q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    let s := lazyReplay next draw q
    have hOld (x : Ω) (b : Bool) (h : cacheLookup x s.entries = some b) : table x = b :=
      hCache x b (lazyStep_preserves_lookup next (draw q) s h)
    have hRecord : s.record = history next table q := ih hOld
    cases h : next (history next table q) with
    | inl b => simp [lazyReplay,lazyStep,show (lazyReplay next draw q).record = _ from hRecord,h,history,answer]
    | inr x =>
      have hNext : next s.record = Sum.inr x := by rw [hRecord,h]
      change (lazyStep next (draw q) s).record = _
      cases hc : cacheLookup x s.entries with
      | some b =>
        simp [lazyStep,hc,hRecord,history,h,answer,hOld x b hc]
      | none =>
        have hAdded : cacheLookup x (lazyStep next (draw q) s).entries = some (draw q x) := by
          simp [lazyStep,hNext,hc,cacheLookup]
        have hDraw := hCache x (draw q x) hAdded
        simp [lazyStep,hc,hRecord,history,h,answer,hDraw]

/-- Every lazy transcript is compatible with an eager table. One such table
uses the final cached values and fills all unqueried entries with false. -/
theorem lazyReplay_record_realizable (next : QueryRule Ω) (draw : ℕ → Ω → Bool) (q : ℕ) :
    ∃ table : Cube Ω, history next table q = (lazyReplay next draw q).record := by
  refine ⟨fun x => (cacheLookup x (lazyReplay next draw q).entries).getD false,?_⟩
  symm
  apply lazyReplay_record_of_final_cache
  intro x b hb
  simp [hb]

noncomputable section

/-- The finite fair tape can include unused positions. They have no
influence on the record at a fixed branch or a repeated key. -/
def tapeDraw {q : ℕ} (tape : Cube (Fin q)) (j : ℕ) (_ : Ω) : Bool :=
  if h : j < q then tape ⟨j,h⟩ else false

private def newAt (next : QueryRule Ω) (table : Cube Ω) (j : ℕ) : Prop :=
  ∃ x, next (history next table j) = Sum.inr x ∧ x ∉ seen next table j

private theorem newTimes_card (next : QueryRule Ω) (table : Cube Ω) (q : ℕ) :
    ((Finset.range q).filter (newAt next table)).card = (seen next table q).card := by
  induction q with
  | zero => simp [seen]
  | succ q ih =>
    have hRange : Finset.range (q+1) = insert q (Finset.range q) := by
      ext j
      simp only [Finset.mem_range,Finset.mem_insert]
      omega
    rw [hRange,Finset.filter_insert]
    cases h : next (history next table q) with
    | inl b => simpa [newAt,h,seen] using ih
    | inr x =>
      have hNew : newAt next table q ↔ x ∉ seen next table q := by simp [newAt,h]
      rw [seen,h]
      by_cases hx : x ∈ seen next table q
      · simp [hNew,hx,Finset.insert_eq_of_mem hx,ih]
      · simp [hNew,hx,Finset.card_insert_of_notMem,Finset.mem_filter,ih]

private def tapeConstraints (next : QueryRule Ω) (table : Cube Ω) (q : ℕ) : Conjunction (Fin q) :=
  ⟨Finset.univ.filter (fun j => newAt next table j.val),
    fun j => answer table (next (history next table j.val))⟩

private theorem tapeConstraints_card (next : QueryRule Ω) (table : Cube Ω) (q : ℕ) :
    (tapeConstraints next table q).support.card = (seen next table q).card := by
  have hImage : ((tapeConstraints next table q).support.image Fin.val) =
      (Finset.range q).filter (newAt next table) := by
    ext j
    simp only [tapeConstraints,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.isLt,hi⟩
    · rintro ⟨hj,hNew⟩
      exact ⟨⟨j,hj⟩,hNew,rfl⟩
  rw [← newTimes_card,← hImage,Finset.card_image_of_injective _ Fin.val_injective]

private theorem tapeConstraints_iff (next : QueryRule Ω) (table : Cube Ω) (q : ℕ)
    (tape : Cube (Fin q)) :
    (lazyReplay next (tapeDraw tape) q).record = history next table q ↔
      (tapeConstraints next table q).holds tape := by
  rw [lazyReplay_record_eq_iff]
  constructor
  · intro h j hj
    obtain ⟨x,hx,hn⟩ := (Finset.mem_filter.mp hj).2
    have he := h j.val j.isLt x hx hn
    simpa [tapeDraw,j.isLt,tapeConstraints,hx,answer] using he
  · intro h j hj x hx hn
    have hj' : (⟨j,hj⟩ : Fin q) ∈ (tapeConstraints next table q).support :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,hx,hn⟩⟩
    have he := h ⟨j,hj⟩ hj'
    simpa [tapeConstraints,hx,answer,tapeDraw,hj] using he

/-- Lazy uniform draws assign the same mass to each realizable record as a
uniform eager table. Both masses are 2 raised to the negative number of
distinct table keys read on the record. -/
theorem lazyReplay_history_mass [Fintype Ω] (next : QueryRule Ω) (table : Cube Ω) (q : ℕ) :
    eventMass (fun tape : Cube (Fin q) =>
      (lazyReplay next (tapeDraw tape) q).record = history next table q) =
      eventMass (fun eager : Cube Ω => history next eager q = history next table q) := by
  let C : Conjunction Ω := ⟨seen next table q,table⟩
  have hTape (tape : Cube (Fin q)) :
      ((lazyReplay next (tapeDraw tape) q).record = history next table q) ↔
        (tapeConstraints next table q).holds tape := tapeConstraints_iff next table q tape
  have hTable (eager : Cube Ω) :
      history next eager q = history next table q ↔ C.holds eager :=
    history_eq_iff_agree_seen next table eager q
  unfold eventMass
  simp_rw [hTape,hTable,conjunction_mass,tapeConstraints_card]
  rfl


/-- The lazy finite-tape and eager uniform-table history laws agree on every
answer list, including lists incompatible with the adaptive rule. -/
theorem lazyReplay_history_eventMass [Fintype Ω] (next : QueryRule Ω) (q : ℕ)
    (record : List Bool) :
    eventMass (fun tape : Cube (Fin q) => (lazyReplay next (tapeDraw tape) q).record = record) =
      eventMass (fun eager : Cube Ω => history next eager q = record) := by
  by_cases h : ∃ table : Cube Ω, history next table q = record
  · obtain ⟨table,hr⟩ := h
    rw [← hr]
    exact lazyReplay_history_mass next table q
  · have hEager (table : Cube Ω) : history next table q ≠ record := fun ht => h ⟨table,ht⟩
    have hLazy (tape : Cube (Fin q)) : (lazyReplay next (tapeDraw tape) q).record ≠ record := by
      intro he
      obtain ⟨table,ht⟩ := lazyReplay_record_realizable next (tapeDraw tape) q
      exact hEager table (ht.trans he)
    simp only [eventMass,hEager,hLazy]
    unfold indicator
    simp [average]


private theorem eventMass_partition_records {X : Type*} [Fintype X] (observe : X → List Bool)
    (S : Finset (List Bool)) (hS : ∀ x, observe x ∈ S) (P : List Bool → Prop) :
    eventMass (fun x => P (observe x)) =
      ∑ r ∈ S.filter P, eventMass (fun x => observe x = r) := by
  have hPoint (x : X) : indicator (fun y => P (observe y)) x =
      ∑ r ∈ S.filter P, indicator (fun y => observe y = r) x := by
    by_cases hp : P (observe x)
    · rw [Finset.sum_eq_single_of_mem (observe x) (Finset.mem_filter.mpr ⟨hS x,hp⟩)]
      · simp [indicator,hp]
      · intro r _ hr
        simp [indicator,hr.symm]
    · symm
      rw [Finset.sum_eq_zero]
      · simp [indicator,hp]
      · intro r hr
        have hn : observe x ≠ r := fun he => hp (he.symm ▸ (Finset.mem_filter.mp hr).2)
        simp [indicator,hn]
  unfold eventMass
  rw [funext hPoint]
  unfold average
  rw [Finset.sum_comm,Finset.mul_sum]

/-- Any event determined by the finite adaptive answer record has exactly
the same probability with a lazy table as with an eager uniform table. -/
theorem lazyReplay_eventMass_eq [Fintype Ω] (next : QueryRule Ω) (q : ℕ)
    (P : List Bool → Prop) :
    eventMass (fun tape : Cube (Fin q) => P (lazyReplay next (tapeDraw tape) q).record) =
      eventMass (fun eager : Cube Ω => P (history next eager q)) := by
  let S := Finset.univ.image (fun eager : Cube Ω => history next eager q)
  have hEager (eager : Cube Ω) : history next eager q ∈ S :=
    Finset.mem_image.mpr ⟨eager,Finset.mem_univ _,rfl⟩
  have hLazy (tape : Cube (Fin q)) : (lazyReplay next (tapeDraw tape) q).record ∈ S := by
    obtain ⟨table,h⟩ := lazyReplay_record_realizable next (tapeDraw tape) q
    exact h ▸ hEager table
  rw [eventMass_partition_records _ S hLazy,eventMass_partition_records _ S hEager]
  exact Finset.sum_congr rfl (fun r _ => lazyReplay_history_eventMass next q r)

end

end LeanPapers.LowRankCuts.AdaptiveTable
