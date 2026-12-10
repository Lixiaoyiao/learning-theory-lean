import LeanPapers.DirectSums.BackgroundCompletionPAC
import LeanPapers.DirectSums.PACWidthSeed
import LeanPapers.DirectSums.ShatteredCompression

/-! Finite-alphabet total factors of prescribed PAC and compression widths. -/

namespace LeanPapers.DirectSums.Lists

theorem compressible_pullback_equiv {X Y V : Type} {F : PartialClass X Y}
    {G : PartialClass X V} {k : ℕ} (e : Y ≃ V)
    (h : ∀ f ∈ F, ∃ g ∈ G, ∀ x y, f x = some y → g x = some (e y))
    (hC : Compressible G k) : Compressible F k := by
  classical
  obtain ⟨C⟩ := hC
  let tag (r : X × Y) := (r.1,e r.2)
  refine ⟨⟨C.budget,C.State,C.finiteState,fun M s x => (C.decode (M.map tag) s x).image e.symm,
    fun M s x => Finset.card_image_le.trans (C.card_decode _ _ _),?_⟩⟩
  intro S hS
  obtain ⟨f,hf,hFit⟩ := hS
  obtain ⟨g,hg,hgFit⟩ := h f hf
  have hTag : Represents G (S.image tag) := by
    refine ⟨g,hg,fun r hr => ?_⟩
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
    exact hgFit _ _ (hFit t ht)
  obtain ⟨M,s,hlen,hM,hCover⟩ := C.consistent _ hTag
  obtain ⟨J,hMap,hLen,hJ⟩ := liftRecords tag S M hM
  refine ⟨J,s,hLen.trans_le hlen,hJ,fun r hr => ?_⟩
  change r.2 ∈ (C.decode (J.map tag) s r.1).image e.symm
  rw [hMap]
  exact Finset.mem_image.mpr ⟨e r.2,hCover (tag r) (Finset.mem_image_of_mem _ hr),e.symm_apply_apply _⟩

def ordinaryProjection {X Y U B : Type} (F : PartialClass X Y) (e : Y ≃ U ⊕ B) :
    PartialClass X U :=
  (fun f x => (f x).bind (fun y => (e y).elim some (fun _ => none))) '' F

theorem ordinaryProjection_pac {X Y U B : Type} {F : PartialClass X Y} {k : ℕ}
    (hF : PACListLearnable F k) (e : Y ≃ U ⊕ B) (default : U) :
    PACListLearnable (ordinaryProjection F e) k := by
  apply pacListLearnable_iff_expected.mpr
  have hE := pacListLearnable_iff_expected.mp hF
  apply hE.pullback id (fun y => e.symm (Sum.inl y))
    (fun y => (e y).elim id (fun _ => default)) (fun _ => by simp)
  rintro _ ⟨f,hf,rfl⟩
  refine ⟨f,hf,fun x y h => ?_⟩
  cases hx : f x with
  | none => simp [hx] at h
  | some z =>
    change (f x).bind (fun a => (e a).elim some (fun _ => none)) = some y at h
    rw [hx,Option.bind_some] at h
    cases hz : e z with
    | inr w => simp [hz] at h
    | inl w =>
      have he : w = y := by simpa [hz] using h
      have hEq : e z = e (e.symm (Sum.inl y)) :=
        (hz.trans (congrArg Sum.inl he)).trans (e.apply_symm_apply _).symm
      exact hx.trans (congrArg some (e.injective hEq))

private theorem extends_to_background {X Y U : Type} {F : PartialClass X Y} {b : ℕ}
    (hb : 0 < b) (e : Y ≃ U ⊕ Fin b) :
    ∀ f ∈ F, ∃ g ∈ backgroundCompletion (ordinaryProjection F e) b,
      ∀ x y, f x = some y → g x = some (e y) := by
  intro f hf
  let g (x : X) := (f x).elim (Sum.inr ⟨0,hb⟩) e
  refine ⟨fun x => some (g x),⟨_,⟨f,hf,rfl⟩,g,?_,rfl⟩,fun x y h => by simp [g,h]⟩
  intro x y h
  cases hF : f x with
  | none => simp [g,hF] at h
  | some v =>
    have he : e v = Sum.inl y := by simpa [g,hF] using h
    simp [hF,he]

private theorem constant_compressible {X Y : Type} (y : Y) :
    Compressible ({fun _ : X => some y} : PartialClass X Y) 1 := by
  classical
  refine ⟨⟨0,Unit,inferInstance,fun _ _ _ => {y},by simp,?_⟩⟩
  rintro S ⟨f,hf,hFit⟩
  obtain rfl := Set.mem_singleton_iff.mp hf
  exact ⟨[],(),by simp,by simp,fun r hr => Finset.mem_singleton.mpr
    (Option.some.inj (hFit r hr)).symm⟩

/-- Every prescribed pair of finite widths (2 ≤ k ≤ a) is attained
by total concepts using exactly a labels. -/
theorem exists_finite_label_total_widths {a k : ℕ} (hk : 2 ≤ k) (hka : k ≤ a) :
    ∃ (X Y : Type) (_ : Fintype Y) (F : PartialClass X Y), Countable X ∧
      Fintype.card Y = a ∧ Nondegenerate F ∧ (∀ f ∈ F, ∀ x, ∃ y, f x = some y) ∧
      ExactCompression F a ∧ ExactPACListWidth F k := by
  classical
  let b := k-1
  let c := a-b
  have hb : 0 < b := by dsimp [b]; omega
  have hc : 0 < c := by dsimp [b,c]; omega
  have ha : 0 < a := by omega
  have hSum : Fintype.card (Fin c ⊕ Fin b) = a := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    dsimp [b,c]
    omega
  let e : Fin a ≃ Fin c ⊕ Fin b := (Fintype.equivFinOfCardEq hSum).symm
  let zero : Fin c := ⟨0,hc⟩
  let y₀ := e.symm (Sum.inl zero)
  obtain ⟨X,F,hX,_,hBF,hKF⟩ := exists_countable_pacList_one_compression_seed a ha
  let D : PartialClass ℕ (Fin a) := {fun _ => some y₀}
  let H := blockUnion F D
  have hBH : ExactCompression H a := by
    refine ⟨ha,by simpa using compressible_full_alphabet H,fun j hj hJ => ?_⟩
    exact hBF.2.2 j hj (compressible_of_blockUnion hJ)
  have hKH : PACListLearnable H 1 := PACListLearnable.blockUnion Nat.one_pos hKF
    (constant_compressible y₀).pacListLearnable
  let K := ordinaryProjection H e
  let Total := backgroundCompletion K b
  have hProj : PACListLearnable K 1 := ordinaryProjection_pac hKH e zero
  have hOrd (n : ℕ) : ∃ x : Fin n ↪ (X ⊕ ℕ), ∃ f ∈ K, ∃ labels : Fin n → Fin c,
      ∀ i, f (x i) = some (labels i) := by
    let f : X ⊕ ℕ → Option (Fin a) := Sum.elim (fun _ => none) (fun _ => some y₀)
    have hf : f ∈ H := Or.inr ⟨fun _ => some y₀,Set.mem_singleton _,rfl⟩
    let x : Fin n ↪ (X ⊕ ℕ) :=
      ⟨fun i => Sum.inr i.val,fun i j he => Fin.ext (Sum.inr_injective he)⟩
    refine ⟨x,_,⟨f,hf,rfl⟩,fun _ => zero,fun i => ?_⟩
    simp [x,f,y₀]
  have hTotK : ExactPACListWidth Total k := by
    have hEq : b+1 = k := by dsimp [b]; omega
    exact hEq ▸ backgroundCompletion_exactPACListWidth hb hProj hOrd
  have hTotB : ExactCompression Total a := by
    refine ⟨ha,hSum ▸ compressible_full_alphabet Total,fun j hj hB => ?_⟩
    exact hBH.2.2 j hj (compressible_pullback_equiv e (extends_to_background hb e) hB)
  letI := hX
  refine ⟨X ⊕ ℕ,Fin c ⊕ Fin b,inferInstance,Total,inferInstance,hSum,?_,
    backgroundCompletion_total,hTotB,hTotK⟩
  obtain ⟨pts,L,h⟩ := backgroundCompletion_cartesianShatters hb (hOrd 1)
  let word : Fin 1 → Fin (b+1) := fun _ => 0
  obtain ⟨g,hg,hFit⟩ := h word
  exact ⟨g,hg,pts 0,L 0 (word 0),hFit 0⟩


/-- A width-one, one-label constant factor supplies the remaining
endpoint-feasible case of the finite-label construction. -/
theorem exists_feasible_finite_label_total_widths {a k : ℕ}
    (h : (a = 1 ∧ k = 1) ∨ (2 ≤ k ∧ k ≤ a)) :
    ∃ (X Y : Type) (_ : Fintype Y) (F : PartialClass X Y), Countable X ∧
      Fintype.card Y = a ∧ Nondegenerate F ∧ (∀ f ∈ F, ∀ x, ∃ y, f x = some y) ∧
      ExactCompression F a ∧ ExactPACListWidth F k := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hk,hka⟩
  · let F : PartialClass ℕ (Fin 1) := {fun _ => some 0}
    have hC : Compressible F 1 := constant_compressible 0
    refine ⟨ℕ,Fin 1,inferInstance,F,inferInstance,Fintype.card_fin 1,?_,?_,
      ⟨Nat.one_pos,hC,fun _ hj _ => hj⟩,⟨Nat.one_pos,hC.pacListLearnable,fun _ hj hlt => by omega⟩⟩
    · exact ⟨fun _ => some 0,Set.mem_singleton _,0,0,rfl⟩
    · intro f hf x
      obtain rfl := Set.mem_singleton_iff.mp hf
      exact ⟨0,rfl⟩
  · exact exists_finite_label_total_widths hk hka

/-- When either marginal PAC width attains its compression width,
the two sharper finite-alphabet endpoints coincide and are attained. -/
theorem exists_finite_label_endpoints_of_one_saturated {a b k l : ℕ}
    (h₁ : (a = 1 ∧ k = 1) ∨ (2 ≤ k ∧ k ≤ a))
    (h₂ : (b = 1 ∧ l = 1) ∨ (2 ≤ l ∧ l ≤ b))
    (hSat : k = a ∨ l = b) :
    ∃ (X Z Y V : Type) (_ : Fintype Y) (_ : Fintype V)
      (F : PartialClass X Y) (G : PartialClass Z V),
        Countable X ∧ Countable Z ∧ Fintype.card Y = a ∧ Fintype.card V = b ∧
        (∀ f ∈ F, ∀ x, ∃ y, f x = some y) ∧ (∀ g ∈ G, ∀ z, ∃ v, g z = some v) ∧
        ExactCompression F a ∧ ExactCompression G b ∧ ExactPACListWidth F k ∧ ExactPACListWidth G l ∧
        ExactCompression (product F G) (a*b) := by
  obtain ⟨X,Y,hY,F,hX,hcY,hFn,hFt,hF,hKF⟩ := exists_feasible_finite_label_total_widths h₁
  obtain ⟨Z,V,hV,G,hZ,hcV,hGn,hGt,hG,hKG⟩ := exists_feasible_finite_label_total_widths h₂
  letI := hY
  letI := hV
  refine ⟨X,Z,Y,V,hY,hV,F,G,hX,hZ,hcY,hcV,hFt,hGt,hF,hG,hKF,hKG,
    Nat.mul_pos hF.1 hG.1,compressible_product hF.2.1 hG.2.1,?_⟩
  intro c hc hC
  rcases hSat with h | h
  · by_cases hk : k = 1
    · obtain ⟨f,hf,x,y,hy⟩ := hFn
      rw [← h,hk,Nat.one_mul]
      exact hG.2.2 _ hc (compressible_projectRight hf hy hC)
    · obtain ⟨C⟩ := hC
      rw [← h,mul_comm]
      exact hG.mul_le_of_cartesianShatters hGn hKF.1
        (hKF.cartesianShatters (by have := hKF.1; omega)) ⟨C.swapFactors⟩
  · by_cases hl : l = 1
    · obtain ⟨g,hg,z,v,hv⟩ := hGn
      rw [← h,hl,Nat.mul_one]
      exact hF.2.2 _ hc (compressible_projectLeft hg hv hC)
    · rw [← h]
      exact hF.mul_le_of_cartesianShatters hFn hKG.1
        (hKG.cartesianShatters (by have := hKG.1; omega)) hC

end LeanPapers.DirectSums.Lists
