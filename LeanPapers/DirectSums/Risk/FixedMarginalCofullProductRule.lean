import LeanPapers.DirectSums.Risk.FixedMarginalCofullMinimax

/-! The dominant-constant event for the concrete prefix product learner. -/

namespace LeanPapers.DirectSums.Risk.CofullMarker

open Set MeasureTheory Classical
open scoped Cardinal

noncomputable section

local instance : MeasurableSpace G := fixedMarginalCofullIdeal.space

abbrev ConstantTarget := cofullConstantTargets CofullK CofullL

private def constantRank : ConstantTarget ≃ (Cardinal.ord (ℵ₁ : Cardinal.{0})).ToType :=
  (cofullConstantTargets_countable_prefixes cofullK_card).choose

/-- Constant targets at most as high as the given target in the
aleph-one well-order, through that target itself. -/
def constantPrefix (t : ConstantTarget) : Set G := Subtype.val '' {u | constantRank u ≤ constantRank t}

theorem constantPrefix_small (t : ConstantTarget) : CofullSmall (constantPrefix t) :=
  (cofullConstantTargets_countable_prefixes cofullK_card).choose_spec t

private theorem constantPrefix_mem_self (t : ConstantTarget) : t.val ∈ constantPrefix t :=
  ⟨t,show constantRank t ≤ constantRank t from le_rfl,rfl⟩

/-- Comparison in the order of the constant targets. -/
def constantPrecedes (a b : ConstantTarget) : Prop := constantRank a ≤ constantRank b

private theorem constantPrefix_mono {a b : ConstantTarget} (h : constantPrecedes a b) :
    constantPrefix a ⊆ constantPrefix b := by
  rintro x ⟨t,ht,rfl⟩
  exact ⟨t,le_trans ht h,rfl⟩

private def readMarker {n : ℕ} (S : Fin n → Record) : Option Target := by
  classical
  exact if h : ∃ i t, (S i).2 = .inr t then some h.choose_spec.choose else none

private theorem readMarker_on_training {n : ℕ} (x : Fin n → Point) (t : Target) :
    readMarker (fun i => trainingRecord t (x i)) =
      (if ∃ i, x i = .inr () then some t else none) := by
  classical
  have hTag (i : Fin n) (u : Target)
      (h : (trainingRecord t (x i)).2 = .inr u) : x i = .inr () ∧ u = t := by
    change targetLabel t (x i) = .inr u at h
    cases hx : x i with
    | inl a => rw [hx] at h; exact False.elim (Sum.inl_ne_inr h)
    | inr a =>
      cases a
      rw [hx] at h
      exact ⟨rfl,(Sum.inr.inj h).symm⟩
  by_cases h : ∃ i, x i = .inr ()
  · have he : ∃ i u, (trainingRecord t (x i)).2 = .inr u := by
      obtain ⟨i,hi⟩ := h
      exact ⟨i,t,by simp [trainingRecord,hi,targetLabel]⟩
    unfold readMarker
    rw [dif_pos he,if_pos h]
    exact congrArg some (hTag he.choose _ he.choose_spec.choose_spec).2
  · have hn : ¬∃ i u, (trainingRecord t (x i)).2 = .inr u := by
      rintro ⟨i,u,hu⟩
      exact h ⟨i,(hTag i u hu).1⟩
    unfold readMarker
    rw [dif_neg hn,if_neg h]

/-- Union of the prefixes of constant targets observed at any marker. -/
def observedConstantPrefixes {r n : ℕ} (S : Fin r → Fin n → Record) : Set G :=
  {x | ∃ (j : Fin r) (t : ConstantTarget), readMarker (S j) = some (.inl t) ∧ x ∈ constantPrefix t}

/-- Labeled training columns for the independent coordinates. -/
def trainingColumns {r n : ℕ} (targets : Fin r → Target)
    (x : Fin r → Fin n → Point) : Fin r → Fin n → Record :=
  fun j i => trainingRecord (targets j) (x j i)

private theorem observedPrefix_eq_dominant {r n : ℕ} {x : Fin r → Fin n → Point}
    {targets : Fin r → Target} {j₀ : Fin r} {t₀ : ConstantTarget}
    (h₀ : targets j₀ = .inl t₀) (hMarker : ∃ i, x j₀ i = .inr ())
    (hRank : ∀ j t, targets j = .inl t → constantPrecedes t t₀) :
    observedConstantPrefixes (trainingColumns targets x) = constantPrefix t₀ := by
  classical
  apply Subset.antisymm
  · rintro y ⟨j,t,hRead,hy⟩
    change readMarker (fun i => trainingRecord (targets j) (x j i)) = _ at hRead
    rw [readMarker_on_training] at hRead
    split at hRead
    · exact constantPrefix_mono (hRank j t (Option.some.inj hRead)) hy
    · cases hRead
  · intro y hy
    refine ⟨j₀,t₀,?_ ,hy⟩
    change readMarker (fun i => trainingRecord (targets j₀) (x j₀ i)) = _
    rw [readMarker_on_training,if_pos hMarker,h₀]

/-- The product learner uses recorded targets where available. Else it
uses the first ordinary record to choose a constant target in the
observed prefix or the translation matching that record. -/
def prefixProductPrediction {r n : ℕ} (S : Fin r → Fin (n+1) → Record)
    (j : Fin r) : Point → Label := by
  classical
  exact match readMarker (S j) with
  | some t => targetLabel t
  | none =>
    match S j 0 with
    | (.inl x,.inl y) =>
      if h : y ∈ cofullConstantTargets CofullK CofullL ∧ y ∈ observedConstantPrefixes S then
        targetLabel (.inl ⟨y,h.1⟩)
      else targetLabel (.inr (y-x))
    | _ => targetLabel (.inr 0)

private theorem prefixProductPrediction_correct {r n : ℕ}
    {x : Fin r → Fin (n+1) → Point} {targets : Fin r → Target}
    {j₀ : Fin r} {t₀ : ConstantTarget} (h₀ : targets j₀ = .inl t₀)
    (hMarker : ∃ i, x j₀ i = .inr ())
    (hRank : ∀ j t, targets j = .inl t → constantPrecedes t t₀)
    (hAvoid : ∀ j s u, targets j = .inr s → x j 0 = .inl u → u+s ∉ constantPrefix t₀) :
    ∀ j q, prefixProductPrediction (trainingColumns targets x) j q = targetLabel (targets j) q := by
  classical
  have hPrefix := observedPrefix_eq_dominant h₀ hMarker hRank
  intro j q
  have hRead : readMarker ((trainingColumns targets x) j) =
      (if ∃ i, x j i = .inr () then some (targets j) else none) :=
    readMarker_on_training (x j) (targets j)
  unfold prefixProductPrediction
  by_cases hM : ∃ i, x j i = .inr ()
  · rw [hRead,if_pos hM]
  · rw [hRead,if_neg hM]
    have hFirst : ∃ u, x j 0 = .inl u := by
      cases hx : x j 0 with
      | inl u => exact ⟨u,rfl⟩
      | inr a => cases a; exact False.elim (hM ⟨0,hx⟩)
    obtain ⟨u,hu⟩ := hFirst
    simp only [trainingColumns,trainingRecord,hu,targetLabel]
    cases ht : targets j with
    | inl t =>
      have hy : t.val ∈ cofullConstantTargets CofullK CofullL ∧
          t.val ∈ observedConstantPrefixes (trainingColumns targets x) :=
        ⟨t.property,hPrefix.symm ▸ (constantPrefix_mono (hRank j t ht) (constantPrefix_mem_self t))⟩
      simp only [ordinaryLabel,dif_pos hy]
      rfl
    | inr s =>
      have hn : ¬(u+s ∈ cofullConstantTargets CofullK CofullL ∧
          u+s ∈ observedConstantPrefixes (trainingColumns targets x)) :=
        fun h => hAvoid j s u ht hu (hPrefix ▸ h.2)
      simp only [ordinaryLabel,dif_neg hn]
      rw [add_comm u s,add_sub_cancel_right]
      cases q <;> rfl

/-- Full rectangle of ordinary input arrays that avoid a given fixed
prefix in every translation coordinate. -/
def dominantGoodRectangle {r n : ℕ} (targets : Fin r → Target) (t₀ : ConstantTarget) :
    Set (Fin r × Fin n → G) :=
  univ.pi (fun i => match targets i.1 with
    | .inl _ => univ
    | .inr s => (fun u => u+s) ⁻¹' (constantPrefix t₀)ᶜ)

theorem dominantGoodRectangle_full {r n : ℕ} (targets : Fin r → Target) (t₀ : ConstantTarget) :
    fixedMarginalCofullIdeal.productMeasure (Fin r × Fin n) (dominantGoodRectangle targets t₀) = 1 := by
  apply fixedMarginalCofullIdeal.productMeasure_box_full
  intro i
  cases h : targets i.1 with
  | inl t => simp only [compl_univ]; exact fixedMarginalCofullIdeal.empty_mem
  | inr s =>
    simp only [← preimage_compl,compl_compl]
    exact (cofullSmall_translate_iff s _).mpr (constantPrefix_small t₀)

/-- Fill a marker pattern with ordinary inputs in its nonmarker entries. -/
def fillMarkerPattern {r n : ℕ} (mask : Fin r → Fin n → Bool) (z : Fin r × Fin n → G)
    (j : Fin r) (i : Fin n) : Point :=
  if mask j i then .inr () else .inl (z (j,i))

/-- When a maximal-rank constant target sees a marker, the prefix
learner gets every test coordinate right throughout the indicated
full rectangle of ordinary training arrays. -/
theorem prefixProductPrediction_on_dominant_rectangle {r n : ℕ}
    (targets : Fin r → Target) (mask : Fin r → Fin (n+1) → Bool)
    {j₀ : Fin r} {t₀ : ConstantTarget} (h₀ : targets j₀ = .inl t₀)
    (hMarker : ∃ i, mask j₀ i = true)
    (hRank : ∀ j t, targets j = .inl t → constantPrecedes t t₀)
    {z : Fin r × Fin (n+1) → G} (hz : z ∈ dominantGoodRectangle targets t₀) :
    ∀ j q, prefixProductPrediction
      (trainingColumns targets (fillMarkerPattern mask z)) j q = targetLabel (targets j) q := by
  refine prefixProductPrediction_correct h₀ ?_ hRank ?_
  · obtain ⟨i,hi⟩ := hMarker
    exact ⟨i,by simp [fillMarkerPattern,hi]⟩
  · intro j s u ht hFirst
    have he : z (j,0) + s ∉ constantPrefix t₀ := by
      have hm := hz (j,0) (Set.mem_univ _)
      change z (j,0) ∈ (match targets j with
        | .inl _ => univ
        | .inr s => (fun u => u+s) ⁻¹' (constantPrefix t₀)ᶜ) at hm
      rw [ht] at hm
      exact hm
    have hEq : z (j,0) = u := by
      unfold fillMarkerPattern at hFirst
      split at hFirst
      · exact False.elim (Sum.inr_ne_inl hFirst)
      · exact Sum.inl.inj hFirst
    simpa only [hEq] using he

end

end LeanPapers.DirectSums.Risk.CofullMarker
