import LeanPapers.DirectSums.DSSixTraceBounds
import Mathlib.Logic.Equiv.Fintype

/-! Relabeling finite six-coordinate Boolean traces. -/

namespace LeanPapers.DirectSums.DS

private theorem xor_cancel_bit (b a : Bool) : ((b ^^ a) ^^ a) = b := by
  cases b <;> cases a <;> rfl

/-- Relabel the coordinates by a permutation and translate the chosen
base row to the all-zero word by coordinatewise XOR. -/
def sixRelabel (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool) :
    (Fin 6 → Bool) ≃ (Fin 6 → Bool) where
  toFun w j := w (e.symm j) ^^ a (e.symm j)
  invFun w i := w (e i) ^^ a i
  left_inv w := funext (fun i => by simp only [Equiv.symm_apply_apply,xor_cancel_bit])
  right_inv w := funext (fun i => by simp only [Equiv.apply_symm_apply,xor_cancel_bit])

@[simp] theorem sixRelabel_self (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool) :
    sixRelabel e a a = fun _ => false := by
  funext i
  exact Bool.xor_self _

/-- Shift and permute all rows of a trace. -/
def sixRelabelTrace (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool)
    (W : Finset (Fin 6 → Bool)) : Finset (Fin 6 → Bool) :=
  W.map (sixRelabel e a).toEmbedding

theorem sixRelabel_mem_trace_iff (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool)
    (W : Finset (Fin 6 → Bool)) (w : Fin 6 → Bool) :
    sixRelabel e a w ∈ sixRelabelTrace e a W ↔ w ∈ W := by
  unfold sixRelabelTrace
  constructor
  · rintro (hw : _ ∈ _)
    obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hw
    exact (sixRelabel e a).injective he ▸ hv
  · exact fun h => Finset.mem_map.mpr ⟨w,h,rfl⟩

/-- A coordinate move is sent to the move in its permuted direction. -/
theorem sixRelabel_flip (e : Equiv.Perm (Fin 6)) (a w : Fin 6 → Bool) (i : Fin 6) :
    sixRelabel e a (sixFlip w i) = sixFlip (sixRelabel e a w) (e i) := by
  funext j
  change (sixFlip w i (e.symm j) ^^ a (e.symm j)) =
    Function.update (sixRelabel e a w) (e i) (!(sixRelabel e a w (e i))) j
  by_cases h : j = e i
  · subst j
    rw [Function.update_self]
    change (Function.update w i (!(w i)) (e.symm (e i)) ^^ a (e.symm (e i))) =
      !(w (e.symm (e i)) ^^ a (e.symm (e i)))
    rw [Equiv.symm_apply_apply,Function.update_self]
    cases w i <;> cases a i <;> rfl
  · have hn : e.symm j ≠ i := by
      intro he
      exact h ((e.apply_symm_apply j).symm.trans (congrArg e he))
    simp only [sixFlip,Function.update_of_ne hn,Function.update_of_ne h]
    rfl

/-- Relabeling permutes the full set of active directions at every
trace row. -/
theorem sixRelabel_activeDirections (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool)
    {W : Finset (Fin 6 → Bool)} {w : Fin 6 → Bool} (hw : w ∈ W) :
    activeDirections (sixRelabelTrace e a W) (sixRelabel e a w) =
      (activeDirections W w).map e.toEmbedding := by
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  have hNew := (sixRelabel_mem_trace_iff e a W w).mpr hw
  rw [mem_activeDirections_iff_sixFlip hNew,← sixRelabel_flip,
    sixRelabel_mem_trace_iff,← mem_activeDirections_iff_sixFlip hw]
  constructor
  · exact fun h => Finset.mem_map.mpr ⟨i,h,rfl⟩
  · intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp h
    exact e.injective he ▸ hj

theorem sixRelabel_activity_card (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool)
    {W : Finset (Fin 6 → Bool)} {w : Fin 6 → Bool} (hw : w ∈ W) :
    (activeDirections (sixRelabelTrace e a W) (sixRelabel e a w)).card =
      (activeDirections W w).card := by
  rw [sixRelabel_activeDirections e a hw,Finset.card_map]

/-- The first three directions in the standard six-bit coordinate
order. -/
def sixFirstThree : Finset (Fin 6) := Finset.Iio 3

theorem exists_sixPerm_map_to_first_three {S : Finset (Fin 6)} (h : S.card = 3) :
    ∃ e : Equiv.Perm (Fin 6), S.map e.toEmbedding = sixFirstThree := by
  classical
  have hC : Fintype.card ↥S = Fintype.card ↥sixFirstThree := by
    simp only [Fintype.card_coe,h,sixFirstThree,Fin.card_Iio]
    rfl
  let f : ↥S ≃ ↥sixFirstThree := Classical.choice (Fintype.card_eq.mp hC)
  let e := f.extendSubtype
  refine ⟨e,?_⟩
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  constructor
  · intro hi
    obtain ⟨u,hu,he⟩ := Finset.mem_map.mp hi
    exact e.injective he ▸ f.extendSubtype_mem u hu
  · intro hi
    have hu : i ∈ S := by
      by_contra hn
      exact f.extendSubtype_not_mem i hn hi
    exact Finset.mem_map.mpr ⟨i,hu,rfl⟩

/-- Normalize a degree-three row to zero with precisely the first
three directions active. -/
theorem sixRelabel_normalize_degree_three {W : Finset (Fin 6 → Bool)} {w : Fin 6 → Bool}
    (hw : w ∈ W) (h : (activeDirections W w).card = 3) :
    ∃ e : Equiv.Perm (Fin 6), (fun _ => false) ∈ sixRelabelTrace e w W ∧
      activeDirections (sixRelabelTrace e w W) (fun _ => false) = sixFirstThree := by
  obtain ⟨e,he⟩ := exists_sixPerm_map_to_first_three h
  have hm := (sixRelabel_mem_trace_iff e w W w).mpr hw
  have ha := (sixRelabel_activeDirections e w hw).trans he
  rw [sixRelabel_self] at hm ha
  exact ⟨e,hm,ha⟩

private theorem full_projection_relabel {I : Type*}
    (W : Finset (Fin 6 → Bool)) (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool)
    (coords : I → Fin 6) :
    (∀ p : I → Bool, ∃ w ∈ sixRelabelTrace e a W, ∀ j, w (e (coords j)) = p j) ↔
      (∀ p : I → Bool, ∃ w ∈ W, ∀ j, w (coords j) = p j) := by
  constructor
  · intro h p
    obtain ⟨w,hw,hMatch⟩ := h (fun i => p i ^^ a (coords i))
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
    refine ⟨v,hv,fun i => ?_⟩
    have he := hMatch i
    change (v (e.symm (e (coords i))) ^^ a (e.symm (e (coords i)))) = (p i ^^ a (coords i)) at he
    rw [Equiv.symm_apply_apply] at he
    exact Bool.xor_left_inj.mp he
  · intro h p
    obtain ⟨v,hv,hMatch⟩ := h (fun i => p i ^^ a (coords i))
    refine ⟨sixRelabel e a v,(sixRelabel_mem_trace_iff e a W v).mpr hv,fun i => ?_⟩
    change (v (e.symm (e (coords i))) ^^ a (e.symm (e (coords i)))) = p i
    rw [Equiv.symm_apply_apply,hMatch,xor_cancel_bit]

/-- A projection is full before relabeling exactly when the
corresponding projection is full after relabeling. -/
theorem sixProjectionFull_relabel {k : ℕ} (W : Finset (Fin 6 → Bool))
    (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool) (coords : Fin k → Fin 6) :
    sixProjectionFull (sixRelabelTrace e a W) (e ∘ coords) ↔ sixProjectionFull W coords :=
  full_projection_relabel W e a coords


/-- Reordering the projected coordinates does not change whether the
projection is full. -/
theorem sixProjectionFull_reorder {k : ℕ} (W : Finset (Fin 6 → Bool))
    (coords : Fin k → Fin 6) (e : Equiv.Perm (Fin k)) :
    sixProjectionFull W (coords ∘ e) ↔ sixProjectionFull W coords := by
  constructor
  · intro h p
    obtain ⟨w,hw,h⟩ := h (p ∘ e)
    exact ⟨w,hw,fun i => by simpa [Function.comp_def] using h (e.symm i)⟩
  · intro h p
    obtain ⟨w,hw,h⟩ := h (p ∘ e.symm)
    exact ⟨w,hw,fun i => by simpa [Function.comp_def] using h (e i)⟩

theorem mem_shatteredBinaryTriples_iff (W : Finset (Fin 6 → Bool)) (S : Finset (Fin 6)) :
    S ∈ shatteredBinaryTriples W ↔
      S.card = 3 ∧ ∀ p : ↥S → Bool, ∃ w ∈ W, ∀ i : ↥S, w i.val = p i := by
  classical
  simp only [shatteredBinaryTriples,Finset.mem_filter,Finset.mem_powersetCard,
    Finset.subset_univ,true_and]

private def relabelSubtype (e : Equiv.Perm (Fin 6)) (S : Finset (Fin 6)) :
    ↥S ≃ ↥(S.map e.toEmbedding) where
  toFun x := ⟨e x.val,Finset.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩
  invFun x := ⟨e.symm x.val,by
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp x.property
    exact ((e.symm_apply_eq).mpr he.symm).symm ▸ hi⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)

theorem shatteredBinaryTriple_relabel_iff (W : Finset (Fin 6 → Bool))
    (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool) (S : Finset (Fin 6)) :
    S.map e.toEmbedding ∈ shatteredBinaryTriples (sixRelabelTrace e a W) ↔
      S ∈ shatteredBinaryTriples W := by
  rw [mem_shatteredBinaryTriples_iff,mem_shatteredBinaryTriples_iff,Finset.card_map]
  apply and_congr_right_iff.mpr
  intro _
  let f := relabelSubtype e S
  rw [← full_projection_relabel W e a (fun i : ↥S => i.val)]
  constructor
  · intro h p
    obtain ⟨w,hw,hFit⟩ := h (p ∘ f.symm)
    refine ⟨w,hw,fun i => ?_⟩
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hFit (f i)
  · intro h p
    obtain ⟨w,hw,hFit⟩ := h (p ∘ f)
    refine ⟨w,hw,fun i => ?_⟩
    have h := hFit (f.symm i)
    change w (f (f.symm i)).val = p (f (f.symm i)) at h
    rwa [Equiv.apply_symm_apply] at h

private def sixCoordinateSetEmbedding (e : Equiv.Perm (Fin 6)) : Finset (Fin 6) ↪ Finset (Fin 6) :=
  ⟨fun S => S.map e.toEmbedding,Finset.map_injective _⟩

/-- The two families of shattered triples are bijective via the
coordinate permutation. -/
theorem sixRelabel_shatteredBinaryTriples (W : Finset (Fin 6 → Bool))
    (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool) :
    shatteredBinaryTriples (sixRelabelTrace e a W) =
      (shatteredBinaryTriples W).map (sixCoordinateSetEmbedding e) := by
  ext S
  have hS : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
    rw [Finset.map_map]
    have h : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl _ :=
      Function.Embedding.ext (fun i => e.apply_symm_apply i)
    rw [h,Finset.map_refl]
  constructor
  · intro h
    exact Finset.mem_map.mpr ⟨S.map e.symm.toEmbedding,
      (shatteredBinaryTriple_relabel_iff W e a _).mp (hS.symm ▸ h),hS⟩
  · rintro h
    obtain ⟨R,hR,rfl⟩ := Finset.mem_map.mp h
    exact (shatteredBinaryTriple_relabel_iff W e a _).mpr hR

theorem sixRelabel_shatteredBinaryTriples_card (W : Finset (Fin 6 → Bool))
    (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool) :
    (shatteredBinaryTriples (sixRelabelTrace e a W)).card = (shatteredBinaryTriples W).card := by
  rw [sixRelabel_shatteredBinaryTriples,Finset.card_map]

/-- The degree-three rows of a six-bit trace. -/
noncomputable def sixTightBoundary (W : Finset (Fin 6 → Bool)) : Finset (Fin 6 → Bool) :=
  W.filter (fun w => (activeDirections W w).card = 3)

/-- Relabeling preserves the degree-three boundary as a subfamily. -/
theorem sixRelabel_tightBoundary (W : Finset (Fin 6 → Bool))
    (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool) :
    sixTightBoundary (sixRelabelTrace e a W) = sixRelabelTrace e a (sixTightBoundary W) := by
  ext v
  obtain ⟨w,rfl⟩ := (sixRelabel e a).surjective v
  rw [sixRelabel_mem_trace_iff]
  simp only [sixTightBoundary,Finset.mem_filter,sixRelabel_mem_trace_iff]
  exact and_congr_right_iff.mpr (fun hw => by rw [sixRelabel_activity_card e a hw])

theorem sixRelabelTrace_subset_iff (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool)
    (U V : Finset (Fin 6 → Bool)) :
    sixRelabelTrace e a U ⊆ sixRelabelTrace e a V ↔ U ⊆ V := by
  constructor
  · intro h w hw
    exact (sixRelabel_mem_trace_iff e a V w).mp (h ((sixRelabel_mem_trace_iff e a U w).mpr hw))
  · intro h v hv
    obtain ⟨w,rfl⟩ := (sixRelabel e a).surjective v
    exact (sixRelabel_mem_trace_iff e a V w).mpr (h ((sixRelabel_mem_trace_iff e a U w).mp hv))

/-- Boundary coverage is invariant when all slices use the same
permutation and XOR mask. -/
theorem sixRelabel_boundary_coverage_iff (W U : Finset (Fin 6 → Bool))
    (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool) :
    sixTightBoundary (sixRelabelTrace e a W) ⊆ sixRelabelTrace e a U ↔
      sixTightBoundary W ⊆ U := by
  rw [sixRelabel_tightBoundary,sixRelabelTrace_subset_iff]

/-- The packed normalized trace contains the zero row, with set
neighbor bits precisely in the first three directions. -/
theorem sixTraceMask_normalized_degree_three {W : Finset (Fin 6 → Bool)}
    {w : Fin 6 → Bool} (hw : w ∈ W) (h : (activeDirections W w).card = 3) :
    ∃ e : Equiv.Perm (Fin 6),
      let v := sixTraceMask (sixRelabelTrace e w W)
      v.getLsbD 0 = true ∧ ∀ j : Fin 6,
        (sixSwap j v).getLsbD 0 = true ↔ j < 3 := by
  obtain ⟨e,hz,ha⟩ := sixRelabel_normalize_degree_three hw h
  have hZero : decodeSix 0 = fun _ => false := by
    funext i
    simp [decodeSix]
  let V := sixRelabelTrace e w W
  have hd : decodeSix 0 ∈ V := hZero.symm ▸ hz
  refine ⟨e,(sixTraceMask_bit 0).mpr hd,fun j => ?_⟩
  change (sixSwap j (sixTraceMask V)).getLsbD (0 : Fin 64) = true ↔ j < 3
  rw [sixSwap_trace_bit,← mem_activeDirections_iff_sixFlip hd,hZero,ha]
  exact Finset.mem_Iio

/-- A common relabeling preserves disjointness of the triples owned
by two slices. -/
theorem sixRelabel_shatteredBinaryTriples_disjoint_iff
    (W U : Finset (Fin 6 → Bool)) (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool) :
    Disjoint (shatteredBinaryTriples (sixRelabelTrace e a W))
      (shatteredBinaryTriples (sixRelabelTrace e a U)) ↔
      Disjoint (shatteredBinaryTriples W) (shatteredBinaryTriples U) := by
  rw [sixRelabel_shatteredBinaryTriples,sixRelabel_shatteredBinaryTriples,
    Finset.disjoint_map (sixCoordinateSetEmbedding e)]


/-- After normalizing a DS-dimension-three slice, its packed trace
still omits a pattern on every quartet. -/
theorem sixRelabel_omits_quartets_of_atMost_three
    (W : Finset (Fin 6 → Bool)) (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool)
    (h : AtMost (↑W : Set (Fin 6 → Bool)) 1 3) :
    sixOmitsEveryQuartet (sixTraceMask (sixRelabelTrace e a W)) = true := by
  apply (sixOmitsEveryQuartet_trace_iff _).mpr
  intro q hFull
  let x : Fin 4 ↪ Fin 6 :=
    (⟨sixQuartetCoords q,sixQuartetCoords_injective q⟩ : Fin 4 ↪ Fin 6).trans e.symm.toEmbedding
  have he : e ∘ x = sixQuartetCoords q := funext (fun i => e.apply_symm_apply _)
  have hf := (sixProjectionFull_relabel W e a x).mp (he.symm ▸ hFull)
  have hGrid := hasDim_of_binary_grid x (fun _ => id) (fun _ => Function.injective_id) hf
  exact (by decide : ¬(4:ℕ) ≤ 3) (h 4 hGrid)

end LeanPapers.DirectSums.DS
