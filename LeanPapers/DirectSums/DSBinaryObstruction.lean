import LeanPapers.DirectSums.BinaryCubeDensity
import LeanPapers.DirectSums.DSFiberProduct

/-! The all-binary case of the eight-direction obstruction. -/

namespace LeanPapers.DirectSums.DS

open scoped BigOperators FinsetFamily

private def wordSupport {I : Type*} [Fintype I] (f : I → Bool) : Finset I :=
  Finset.univ.filter (fun i => f i = true)

private theorem mem_wordSupport {I : Type*} [Fintype I] (f : I → Bool) (i : I) :
    i ∈ wordSupport f ↔ f i = true := by simp [wordSupport]

private theorem wordSupport_injective {I : Type*} [Fintype I] :
    Function.Injective (wordSupport (I := I)) := by
  intro f g h
  funext i
  have he : f i = true ↔ g i = true := by simp [← mem_wordSupport,h]
  cases hf : f i <;> cases hg : g i <;> simp [hf,hg] at he ⊢

private theorem support_vcDim_le {W : Finset (Fin 8 → Bool)} {d : ℕ}
    (hW : AtMost (↑W : Set (Fin 8 → Bool)) 1 d) :
    (W.map ⟨wordSupport,wordSupport_injective⟩).vcDim ≤ d := by
  classical
  let V := W.map ⟨wordSupport,wordSupport_injective⟩
  unfold Finset.vcDim
  apply Finset.sup_le
  intro s hs
  have hS : V.Shatters s := Finset.mem_shatterer.mp hs
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let x : Fin s.card ↪ Fin 8 := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let all : Finset (Fin s.card → Bool) := Finset.univ
  have hCube : Cube 1 all := by
    refine cube_one_iff.mpr ⟨Finset.univ_nonempty,fun b _ i => ?_⟩
    let b' := Function.update b i (!(b i))
    refine ⟨b',Finset.mem_univ _,fun h => ?_,fun j hji => Function.update_of_ne hji _ _⟩
    have hh := congrFun h i
    change Function.update b i (!(b i)) i = b i at hh
    rw [Function.update_self] at hh
    cases b i <;> simp_all
  apply hW
  refine ⟨x,all,hCube,fun b _ => ?_⟩
  let t := s.filter (fun i => ∃ j, x j = i ∧ b j = true)
  obtain ⟨z,hz,hInt⟩ := hS (Finset.filter_subset _ _ : t ⊆ s)
  obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hz
  refine ⟨f,hf,fun j => ?_⟩
  have hx : x j ∈ s := (e j).property
  have he : b j = true ↔ x j ∈ t := by
    refine ⟨fun h => Finset.mem_filter.mpr ⟨hx,j,rfl,h⟩,fun h => ?_⟩
    obtain ⟨_,k,hkj,hk⟩ := Finset.mem_filter.mp h
    rwa [x.injective hkj] at hk
  have hF : f (x j) = true ↔ x j ∈ t := by
    change s ∩ wordSupport f = t at hInt
    rw [← hInt,Finset.mem_inter,mem_wordSupport]
    exact ⟨fun hf => ⟨hx,hf⟩,And.right⟩
  have ht : b j = true ↔ f (x j) = true := he.trans hF.symm
  cases hb : b j <;> cases hf : f (x j) <;> simp [hb,hf] at ht ⊢

private theorem wordSupport_update_not {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → Bool) (i : I) :
    wordSupport (Function.update w i (!(w i))) = cubeFlip (wordSupport w) i := by
  ext j
  by_cases hij : j = i
  · subst j
    cases h : w i <;> simp [cubeFlip,mem_wordSupport,h]
  · cases h : w i <;> simp [cubeFlip,mem_wordSupport,hij,h]

private theorem mem_activeDirections_iff {I : Type*} [Fintype I] [DecidableEq I]
    {W : Finset (I → Bool)} {w : I → Bool} (hw : w ∈ W) (i : I) :
    i ∈ activeDirections W w ↔ Function.update w i (!(w i)) ∈ W := by
  classical
  let w' := Function.update w i (!(w i))
  have hSame : SameOff i w' w := fun j hj => Function.update_of_ne hj _ _
  have hNe : w' ≠ w := by
    intro h
    have he := congrFun h i
    change Function.update w i (!(w i)) i = w i at he
    rw [Function.update_self] at he
    cases w i <;> simp_all
  rw [activeDirections,Finset.mem_filter]
  constructor
  · intro ⟨_,h⟩
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h
    have h₂ : ∃ v ∈ directionFiber W i w, v ≠ w := by
      by_cases ha' : a = w
      · exact ⟨b,hb,fun hb' => hab (ha'.trans hb'.symm)⟩
      · exact ⟨a,ha,ha'⟩
    obtain ⟨v,hv,hv'⟩ := h₂
    have hForm := Finset.mem_filter.mp hv
    have hbit : v i ≠ w i := fun he => hv' (eq_of_sameOff_of_eq hForm.2 he)
    have hFit : v i = w' i := by
      change v i = Function.update w i (!(w i)) i
      rw [Function.update_self]
      cases h₁ : w i <;> cases h₂ : v i <;> simp [h₁,h₂] at hbit ⊢
    have hEq : v = w' := eq_of_sameOff_of_eq
      (fun j hj => (hForm.2 j hj).trans (hSame j hj).symm) hFit
    change w' ∈ W
    rw [← hEq]
    exact hForm.1
  · intro h
    exact ⟨Finset.mem_univ _,Finset.one_lt_card.mpr
      ⟨w',Finset.mem_filter.mpr ⟨h,hSame⟩,
        w,Finset.mem_filter.mpr ⟨hw,fun _ _ => rfl⟩,hNe⟩⟩

/-- A binary marginal of ordinary DS dimension at most three has mean
directional activity strictly less than five on eight coordinates. -/
theorem binary_trace_eight_total_activity_lt {W : Finset (Fin 8 → Bool)}
    (hW : W.Nonempty) (hDS : AtMost (↑W : Set (Fin 8 → Bool)) 1 3) :
    (∑ w ∈ W, (activeDirections W w).card) < 5 * W.card := by
  classical
  let support : (Fin 8 → Bool) ↪ Finset (Fin 8) := ⟨wordSupport,wordSupport_injective⟩
  let V := W.map support
  have hp (w : Fin 8 → Bool) (hw : w ∈ W) :
      (activeDirections W w).card = cubeDegree V (support w) := by
    unfold cubeDegree
    congr 1
    ext i
    rw [mem_activeDirections_iff hw,Finset.mem_filter]
    have he : cubeFlip (support w) i = support (Function.update w i (!(w i))) :=
      (wordSupport_update_not w i).symm
    rw [he]
    simp only [Finset.mem_univ,true_and,V,Finset.mem_map]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨v,hv,he'⟩ => support.injective he' ▸ hv⟩
  calc
    _ = ∑ w ∈ W, cubeDegree V (support w) := Finset.sum_congr rfl hp
    _ = ∑ v ∈ V, cubeDegree V v := (Finset.sum_map ..).symm
    _ = 2 * cubeEdgeCount V := sum_cubeDegree_eq_twice_edges V
    _ < 5 * V.card := binary_cube_edge_density_lt_five hW.map (support_vcDim_le hDS)
    _ = _ := by simp [V]

/-- An eight-coordinate binary trace of ordinary DS dimension at most
three contains a row with at most four active directions. -/
theorem exists_binary_eight_low_activity {W : Finset (Fin 8 → Bool)}
    (hW : W.Nonempty) (hDS : AtMost (↑W : Set (Fin 8 → Bool)) 1 3) :
    ∃ w ∈ W, (activeDirections W w).card ≤ 4 := by
  by_contra! h
  have hl : 5*W.card ≤ ∑ w ∈ W, (activeDirections W w).card := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum fun w hw => Nat.succ_le_of_lt (h w hw))
  exact (not_le_of_gt (binary_trace_eight_total_activity_lt hW hDS)) hl

/-- If either factor is binary, the ordinary DS dimension of a product
of two dimension-at-most-three classes is at most seven. -/
theorem ordinary_product_atMost_seven_of_binary_left {X Z L : Type*}
    {F : Set (X → Bool)} {G : Set (Z → L)} (hF : AtMost F 1 3) (hG : AtMost G 1 3) :
    AtMost (product F G) 1 7 := by
  classical
  intro n hn
  by_contra! h
  obtain ⟨x,rows,hc,hrep⟩ := hn.lowerLength (by omega : 8 ≤ n)
  let proj (v : Fin 8 → Bool × L) (i : Fin 8) : Bool := (v i).1
  let V := rows.image proj
  have hproj : ∀ v ∈ V, ∃ f ∈ F, v = f ∘ (Prod.fst ∘ x) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_,⟨f,hf,g,hg,rfl⟩,hfit⟩ := hrep w hw
    exact ⟨f,hf,funext (fun i => congrArg Prod.fst (hfit i))⟩
  have hV : AtMost (↑V : Set (Fin 8 → Bool)) 1 3 :=
    atMost_of_indexed_trace 1 3 (by decide) hF _ hproj
  obtain ⟨v,hv,hact⟩ := exists_binary_eight_low_activity (hc.nonempty.image proj) hV
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  let D := Finset.univ \ activeDirections V (proj w)
  let e : ↥D ≃ Fin D.card := Fintype.equivFinOfCardEq (Fintype.card_coe D)
  let s : Fin D.card ↪ Fin 8 := e.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hfix : ∀ u ∈ rows, ∀ v ∈ rows, (∀ j, (u j).1 = (w j).1) →
      ∀ j, SameOff (s j) v u → (v (s j)).1 = (u (s j)).1 := by
    intro u hu v hv huw j hj
    by_contra hj'
    have h₁ : proj u ∈ directionFiber V (s j) (proj w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj hu,fun i _ => huw i⟩
    have h₂ : proj v ∈ directionFiber V (s j) (proj w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj hv,fun i hi =>
        (congrArg Prod.fst (hj i hi)).trans (huw i)⟩
    have hne : proj u ≠ proj v := fun he => hj' (congrFun he (s j)).symm
    have hcard := Finset.one_lt_card.mpr ⟨_,h₁,_,h₂,hne⟩
    have hjD := (e.symm j).property
    exact (Finset.mem_sdiff.mp hjD).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcard⟩)
  have hsize : D.card ≤ 3 := hG _ (SixCycles.second_on_fixed_directions (by decide) hc hrep hw s hfix)
  have hDcard : D.card = 8 - (activeDirections V (proj w)).card := by
    simp [D,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  change (activeDirections V (proj w)).card ≤ 4 at hact
  omega

/-- Right-binary version of the ordinary DS dimension-seven bound. -/
theorem ordinary_product_atMost_seven_of_binary_right {X Y Z : Type*}
    {F : Set (X → Y)} {G : Set (Z → Bool)} (hF : AtMost F 1 3) (hG : AtMost G 1 3) :
    AtMost (product F G) 1 7 := fun n hn =>
  ordinary_product_atMost_seven_of_binary_left hG hF n hn.swap

end LeanPapers.DirectSums.DS
