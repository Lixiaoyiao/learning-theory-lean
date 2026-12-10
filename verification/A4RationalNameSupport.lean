import A4VaryingRationalNames

/-! A countable family of Boolean rational names can be read measurably from
one countable set of random coordinates. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open Set MeasureTheory Filter
open scoped bSet Flypitch Classical

noncomputable section

private def readRational {X : Type*} (B : ℚ → Set X) (x : X) : ℚ :=
  if h : ∃! q, x ∈ B q then h.exists.choose else 0

private theorem readRational_eq_of_unique {X : Type*} (B : ℚ → Set X) (x : X)
    {q : ℚ} (h : ∃! r, x ∈ B r) (hq : x ∈ B q) : readRational B x = q := by
  rw [readRational,dif_pos h]
  have hChoose := Classical.choose_spec h.exists
  have hCopy := h
  obtain ⟨r,_,hu⟩ := hCopy
  exact (hu _ hChoose).trans (hu _ hq).symm

private theorem measurable_readRational {X : Type*} [MeasurableSpace X]
    (B : ℚ → Set X) (hB : ∀ q, MeasurableSet (B q)) :
    Measurable fun x => (readRational B x : ℝ) := by
  let U (q : ℚ) := B q ∩ ⋂ r : {r : ℚ // r ≠ q}, (B r)ᶜ
  have hU (q : ℚ) : MeasurableSet (U q) :=
    (hB q).inter (MeasurableSet.iInter fun r => (hB r).compl)
  have hUni (x : X) (q : ℚ) : x ∈ U q ↔ x ∈ B q ∧ ∀ r, x ∈ B r → r = q := by
    constructor
    · intro hx
      refine ⟨hx.1,fun r hr => ?_⟩
      by_contra h
      exact (mem_iInter.mp hx.2 ⟨r,h⟩) hr
    · rintro ⟨hq,hx⟩
      exact ⟨hq,mem_iInter.mpr (fun r hr => r.property (hx r hr))⟩
  have hFiber (q : ℚ) : MeasurableSet {x : X | readRational B x = q} := by
    have hEq : {x : X | readRational B x = q} = U q ∪ (if q = 0 then (⋃ r, U r)ᶜ else ∅) := by
      ext x
      by_cases h : ∃! r, x ∈ B r
      · have hCopy := h
        obtain ⟨r,hr,hu⟩ := hCopy
        have hd := readRational_eq_of_unique B x h hr
        have hz : x ∉ (⋃ r, U r)ᶜ := fun hx => hx (mem_iUnion.mpr ⟨r,(hUni x r).mpr ⟨hr,hu⟩⟩)
        have hI : x ∈ U q ↔ r = q := by
          constructor
          · exact fun hq => ((hUni x q).mp hq).2 r hr
          · rintro rfl
            exact (hUni x r).mpr ⟨hr,hu⟩
        by_cases hq : q = 0
        · simpa only [mem_setOf_eq,hd,mem_union,hq,if_true,hz,or_false] using hI.symm
        · simpa only [mem_setOf_eq,hd,mem_union,hq,if_false,mem_empty_iff_false,or_false] using hI.symm
      · have hu (r : ℚ) : x ∉ U r := fun hr => h ⟨r,((hUni x r).mp hr).1,((hUni x r).mp hr).2⟩
        have hz : x ∈ (⋃ r, U r)ᶜ := fun hx => let ⟨r,hr⟩ := mem_iUnion.mp hx; hu r hr
        have hd : readRational B x = 0 := dif_neg h
        by_cases hq : q = 0
        · simp only [mem_setOf_eq,hd,mem_union,hq,if_true,hu,hz,or_true]
        · simp only [mem_setOf_eq,hd,mem_union,hq,if_false,hu,mem_empty_iff_false,or_self]
          exact ⟨Eq.symm.mt hq,False.elim⟩
    rw [hEq]
    apply (hU q).union
    split
    · exact (MeasurableSet.iUnion hU).compl
    · exact MeasurableSet.empty
  intro s _
  have he : (fun x => (readRational B x : ℝ)) ⁻¹' s =
      ⋃ q : {q : ℚ // (q : ℝ) ∈ s}, {x | readRational B x = q.val} := by
    ext x
    constructor
    · exact fun hx => mem_iUnion.mpr ⟨⟨readRational B x,hx⟩,rfl⟩
    · intro hx
      obtain ⟨q,hq⟩ := mem_iUnion.mp hx
      change readRational B x = q.val at hq
      change (readRational B x : ℝ) ∈ s
      rw [hq]
      exact q.property
  rw [he]
  exact MeasurableSet.iUnion fun q => hFiber q.val

private theorem rationalName_eq_tags_iSup {I : Type} (x : RandomRationalName I) :
    (⨆ q : ℚ, x =ᴮ rationalNameTag q) = (x ∈ᴮ rationalNameCarrier I) := by
  rw [bSet.mem_unfold]
  change (⨆ q : ℚ, x =ᴮ rationalNameTag q) =
    ⨆ q : ℚ, (⊤ : RandomRealProbabilityAlgebra I) ⊓ (x =ᴮ rationalNameTag q)
  simp only [top_inf_eq]

set_option maxHeartbeats 800000 in
/-- Each countable family of names forced to be rational agrees, with Boolean
value top, with names decoded measurably from a common countable support. -/
theorem rationalNames_have_countable_support {I J : Type} [Countable J]
    (x : J → RandomRationalName I)
    (hx : ∀ j, (x j ∈ᴮ rationalNameCarrier I) = ⊤) :
    ∃ S : Set I, S.Countable ∧ ∃ read : J → (S → ℕ → Bool) → ℚ,
      ∃ hm : ∀ j, Measurable fun v => (read j v : ℝ),
        ∀ j, (x j =ᴮ measurableRationalValueName (read j ∘ S.restrict)
          ((hm j).comp (Set.measurable_restrict S))) = ⊤ := by
  let μ := randomRealProductMeasure I
  let z (p : J × ℚ) : RandomRealProbabilityAlgebra I := (x p.1 =ᴮ rationalNameTag p.2)
  obtain ⟨S,hS,B,hB,hRead⟩ := exists_countable_coordinate_representatives z
  let R : (I → ℕ → Bool) → S → ℕ → Bool := S.restrict
  have hR : Measurable R := Set.measurable_restrict S
  let read (j : J) := readRational (fun q => B (j,q))
  have hm (j : J) : Measurable fun v => (read j v : ℝ) :=
    measurable_readRational _ (fun q => hB (j,q))
  refine ⟨S,hS,read,hm,fun j => ?_⟩
  let A (q : ℚ) : Set (I → ℕ → Bool) := R ⁻¹' B (j,q)
  have hA (q : ℚ) : MeasurableSet (A q) := (hB (j,q)).preimage hR
  have hRepr (q : ℚ) : (ofSet (A q) (hA q) : RandomRealProbabilityAlgebra I) =
      (x j =ᴮ rationalNameTag q) := hRead (j,q)
  have hExists : ∀ᵐ ω ∂μ, ∃ q, ω ∈ A q := by
    have hU : (ofSet (⋃ q, A q) (MeasurableSet.iUnion hA) : RandomRealProbabilityAlgebra I) = ⊤ := by
      rw [ofSet_iUnion A hA]
      simp_rw [hRepr]
      exact (rationalName_eq_tags_iSup (x j)).trans (hx j)
    have hAE := (ofSet_le_iff (μ := μ) MeasurableSet.univ (MeasurableSet.iUnion hA)).mp
      (ofSet_univ.trans hU.symm).le
    exact hAE.mono (fun _ hω => mem_iUnion.mp (hω trivial))
  have hPair (q r : ℚ) : ∀ᵐ ω ∂μ, q ≠ r → ω ∉ A q ∩ A r := by
    by_cases h : q = r
    · exact Eventually.of_forall (fun _ hqr => (hqr h).elim)
    have hBot : (ofSet (A q ∩ A r) ((hA q).inter (hA r)) : RandomRealProbabilityAlgebra I) = ⊥ := by
      rw [ofSet_inter (hA q) (hA r),hRepr,hRepr]
      apply le_antisymm _ bot_le
      exact (bSet.bv_trans (bSet.bv_symm inf_le_left) inf_le_right).trans_eq (rationalNameTag_neq h)
    have hz := (ofSet_eq_bot_iff (μ := μ) _).mp hBot
    exact ((ae_iff).mpr (by simpa only [not_not] using hz)).mono (fun _ hω _ => hω)
  have hUnique : ∀ᵐ ω ∂μ, ∃! q, ω ∈ A q := by
    have hP := ae_all_iff.mpr (fun q => ae_all_iff.mpr (hPair q))
    filter_upwards [hExists,hP] with ω hE hP
    obtain ⟨q,hq⟩ := hE
    exact ⟨q,hq,fun r hr => not_ne_iff.mp (fun h => hP r q h ⟨hr,hq⟩)⟩
  let f : (I → ℕ → Bool) → ℚ := read j ∘ R
  have hf : Measurable fun ω => (f ω : ℝ) := (hm j).comp hR
  let M := measurableRationalValueName f hf
  change (x j =ᴮ M) = ⊤
  apply le_antisymm le_top
  rw [← iSup_rationalValueBit f hf]
  apply iSup_le
  intro q
  have hq : rationalValueBit f hf q ≤ (x j =ᴮ rationalNameTag q) := by
    rw [← hRepr q,rationalValueBit]
    apply (ofSet_le_iff (μ := μ) _ _).mpr
    filter_upwards [hUnique] with ω hEx hF
    have hxCopy := hEx
    obtain ⟨r,hr,_⟩ := hxCopy
    have hEq : f ω = r := readRational_eq_of_unique _ _ hEx hr
    change f ω = q at hF
    rwa [← hF,hEq]
  exact bSet.bv_trans hq (bSet.bv_symm (rationalValueBit_forces_tag f hf q))

#print axioms rationalNames_have_countable_support

end
