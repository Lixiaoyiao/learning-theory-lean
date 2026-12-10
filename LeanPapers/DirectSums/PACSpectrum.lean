import LeanPapers.DirectSums.CompressionPAC
import LeanPapers.DirectSums.FreeCompletion
import LeanPapers.DirectSums.CountableListBlock

/-! The PAC spectrum of independent products and preservation under free completion. -/

namespace LeanPapers.DirectSums.Lists

open DS

universe u v w z
variable {X : Type u} {Y : Type v} {Z : Type w} {V : Type z}

/-- Every finite-compression pair has product PAC width in the proposed spectrum. -/
theorem pacListWidth_product_mem_spectrum {F : PartialClass X Y} {G : PartialClass Z V}
    {a b : ℕ} (hF : ExactCompression F a) (hG : ExactCompression G b)
    (hFn : Nondegenerate F) (hGn : Nondegenerate G) :
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ a ∧ 1 ≤ j ∧ j ≤ b ∧
      pacListWidth (product F G) = ((i*j : ℕ) : ℕ∞) := by
  have hFa := hF.pacListWidth_le
  have hGb := hG.pacListWidth_le
  have hi := ENat.coe_toNat (ne_of_lt (hFa.trans_lt (ENat.coe_lt_top a)))
  have hj := ENat.coe_toNat (ne_of_lt (hGb.trans_lt (ENat.coe_lt_top b)))
  refine ⟨(pacListWidth F).toNat,(pacListWidth G).toNat,?_,?_,?_,?_,?_⟩
  · exact_mod_cast hi ▸ one_le_pacListWidth F
  · exact_mod_cast hi ▸ hFa
  · exact_mod_cast hj ▸ one_le_pacListWidth G
  · exact_mod_cast hj ▸ hGb
  · rw [pacListWidth_product hFn hGn, Nat.cast_mul, hi, hj]

private theorem cube_image_rows {I A B : Type*} [DecidableEq (I → B)] {W : Finset (I → A)} {k : ℕ}
    (hW : Cube k W) (label : I → A → B)
    (hinj : Set.InjOn (fun r i => label i (r i)) (W : Set (I → A))) :
    Cube k (W.image (fun r i => label i (r i))) := by
  classical
  refine ⟨hW.nonempty.image _,?_⟩
  intro r hr i
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨e,he,hef⟩ := hW.fiber s hs i
  refine ⟨fun t j => label j (e t j),fun a b hab => he (hinj (hef a).1 (hef b).1 hab),?_⟩
  intro t
  refine ⟨Finset.mem_image.mpr ⟨e t,(hef t).1,rfl⟩,fun j hj => ?_⟩
  exact congrArg (label j) ((hef t).2 j hj)

theorem HasDefinedCube.to_freeCompletion {F : PartialClass X Y} {k n : ℕ}
    (h : HasDefinedCube F k n) : HasDefinedCube (freeCompletion F) k n := by
  classical
  obtain ⟨x,W,hW,hrep⟩ := h
  let tag (u : Fin n → Y) (i : Fin n) : CompletionLabel F := Sum.inl (u i)
  refine ⟨x,W.image tag,cube_image_rows hW (fun _ => Sum.inl) ?_,?_⟩
  · intro u _ v _ h
    exact funext (fun i => Sum.inl_injective (congrFun h i))
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨f,hF,hf⟩ := hrep v hv
    refine ⟨fun z => some (completeValue ⟨f,hF⟩ z),⟨⟨f,hF⟩,rfl⟩,fun i => ?_⟩
    simp [completeValue,hf,tag]

/-- A private label fixes the whole row. At rank at least one, a cube
of dimension at least two therefore uses only the original labels. -/
theorem HasDefinedCube.of_freeCompletion {F : PartialClass X Y} {k n : ℕ}
    (h : HasDefinedCube (freeCompletion F) k n) (hk : 0 < k) (hn : 2 ≤ n) :
    HasDefinedCube F k n := by
  classical
  obtain ⟨x,W,hW,hrep⟩ := h
  have hrep' (u : Fin n → CompletionLabel F) (hu : u ∈ W) :
      ∃ f : ↥F, ∀ i, completeValue f (x i) = u i := by
    obtain ⟨_,⟨f,rfl⟩,hf⟩ := hrep u hu
    exact ⟨f,fun i => Option.some.inj (hf i)⟩
  have hprivate {f g : ↥F} {t : X} (h : completeValue f t = Sum.inr g) : f = g := by
    cases hx : f.val t <;> simp [completeValue,hx] at h
    exact h
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hord (u : Fin n → CompletionLabel F) (hu : u ∈ W) (i : Fin n) :
      ∃ y : Y, u i = Sum.inl y := by
    cases hui : u i with
    | inl y => exact ⟨y,rfl⟩
    | inr g =>
      obtain ⟨j,hji⟩ := exists_ne i
      obtain ⟨e,he,hef⟩ := hW.fiber u hu j
      have heq (t : Fin (k+1)) : e t = fun q => completeValue g (x q) := by
        obtain ⟨f,hf⟩ := hrep' (e t) (hef t).1
        have hfg := hprivate ((hf i).trans (((hef t).2 i (Ne.symm hji)).trans hui))
        subst f
        exact funext (fun q => (hf q).symm)
      let i₀ : Fin (k+1) := ⟨0,by omega⟩
      let i₁ : Fin (k+1) := ⟨1,by omega⟩
      have heq' := congrArg Fin.val (he ((heq i₀).trans (heq i₁).symm))
      simp [i₀,i₁] at heq'
  obtain ⟨r,hr⟩ := hW.nonempty
  obtain ⟨default,_⟩ := hord r hr ⟨0,by omega⟩
  let erase : CompletionLabel F → Y := Sum.elim id (fun _ => default)
  let forget (u : Fin n → CompletionLabel F) (i : Fin n) : Y := erase (u i)
  have htag (u : Fin n → CompletionLabel F) (hu : u ∈ W) (i : Fin n) :
      Sum.inl (forget u i) = u i := by
    obtain ⟨y,hy⟩ := hord u hu i
    simp [forget,erase,hy]
  refine ⟨x,W.image forget,cube_image_rows hW (fun _ => erase) ?_,?_⟩
  · intro u hu v hv h
    exact funext (fun i => (htag u hu i).symm.trans
      ((congrArg Sum.inl (congrFun h i)).trans (htag v hv i)))
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨f,hf⟩ := hrep' v hv
    refine ⟨f.val,f.property,fun i => ?_⟩
    have he := (hf i).trans (htag v hv i).symm
    cases hx : f.val (x i) <;> simp [completeValue,hx] at he ⊢
    exact he

theorem pacListLearnable_freeCompletion_iff {F : PartialClass X Y} {k : ℕ} (hk : 0 < k) :
    PACListLearnable (freeCompletion F) k ↔ PACListLearnable F k := by
  rw [pacListLearnable_iff_definedAtMost hk,pacListLearnable_iff_definedAtMost hk]
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d,fun _ h => hd _ h.to_freeCompletion⟩
  · rintro ⟨d,hd⟩
    refine ⟨max 1 d,fun n h => ?_⟩
    by_cases hn : 2 ≤ n
    · exact (hd _ (h.of_freeCompletion hk hn)).trans (le_max_right _ _)
    · exact (show n ≤ 1 by omega).trans (le_max_left _ _)

theorem pacListWidth_freeCompletion (F : PartialClass X Y) :
    pacListWidth (freeCompletion F) = pacListWidth F := by
  classical
  have h (k : ℕ) : (0 < k ∧ PACListLearnable (freeCompletion F) k) =
      (0 < k ∧ PACListLearnable F k) :=
    propext (and_congr_right (pacListLearnable_freeCompletion_iff (F := F)))
  unfold pacListWidth
  simp only [h]


theorem CartesianShatters.hasDefinedCube {F : PartialClass X Y} {a n k : ℕ}
    (h : CartesianShatters F a n) (hk : k < a) : HasDefinedCube F k n := by
  classical
  obtain ⟨x,label,hfit⟩ := h
  have hcube : Cube k (Finset.univ : Finset (Fin n → Fin a)) := by
    let f : Fin a := ⟨0,by omega⟩
    refine ⟨⟨fun _ => f,Finset.mem_univ _⟩,?_⟩
    intro r _ i
    let e (t : Fin (k+1)) := Function.update r i (Fin.castLE (Nat.succ_le_of_lt hk) t)
    refine ⟨e,?_ , fun t => ⟨Finset.mem_univ _,fun j hj => ?_⟩⟩
    · intro s t h
      exact Fin.castLE_injective (Nat.succ_le_of_lt hk) (by simpa [e] using congrFun h i)
    · simp [e,Function.update_of_ne hj]
  let encode (r : Fin n → Fin a) (i : Fin n) := label i (r i)
  refine ⟨x,Finset.univ.image encode,cube_image_rows hcube (fun i => label i) ?_,?_⟩
  · intro r _ s _ he
    exact funext (fun i => (label i).injective (congrFun he i))
  · intro r hr
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hr
    exact hfit s

theorem finitePrefixAlphabet_exactPACListWidth {a : ℕ} (default : Fin a) :
    ExactPACListWidth (finitePrefixAlphabet default) a := by
  have h := (finitePrefixAlphabet_exact default).2
  refine ⟨h.1,h.2.1.pacListLearnable,fun k _ hk => ?_⟩
  exact not_pacListLearnable_of_unbounded_cubes
    (fun n => (finitePrefixAlphabet_shatters default n).hasDefinedCube hk)

theorem total_finitePrefixAlphabet_exists {a : ℕ} (ha : 0 < a) :
    ∃ (V : Type) (_ : Countable V) (F : PartialClass ℕ V), Nondegenerate F ∧
      (∀ f ∈ F, ∀ x, ∃ y, f x = some y) ∧
      ExactCompression F a ∧ pacListWidth F = (a : ℕ∞) := by
  let d : Fin a := ⟨0,ha⟩
  let F := finitePrefixAlphabet d
  refine ⟨CompletionLabel F,finitePrefixCompletionLabel_countable d,freeCompletion F,?_,?_,?_,?_⟩
  · obtain ⟨f,hf,_⟩ := finitePrefixAlphabet_extends d ∅ (fun _ => d)
    exact ⟨fun x => some (completeValue ⟨f,hf⟩ x),⟨⟨f,hf⟩,rfl⟩,
      0,completeValue ⟨f,hf⟩ 0,rfl⟩
  · rintro _ ⟨f,rfl⟩ x
    exact ⟨completeValue f x,rfl⟩
  · exact exactCompression_freeCompletion_iff.mpr (finitePrefixAlphabet_exact d).2
  · rw [pacListWidth_freeCompletion,pacListWidth_eq_of_exact (finitePrefixAlphabet_exactPACListWidth d)]

/-- The top point of the PAC spectrum is attained by total classes with
countable label sets. -/
theorem pacListWidthProduct_realizes_upper_endpoint {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (Y V : Type) (_ : Countable Y) (_ : Countable V) (F : PartialClass ℕ Y)
      (G : PartialClass ℕ V), (∀ f ∈ F, ∀ x, ∃ y, f x = some y) ∧
      (∀ g ∈ G, ∀ z, ∃ v, g z = some v) ∧ ExactCompression F a ∧ ExactCompression G b ∧
      pacListWidth (product F G) = ((a*b : ℕ) : ℕ∞) := by
  obtain ⟨Y,hY,F,hFn,hFt,hFa,hKf⟩ := total_finitePrefixAlphabet_exists ha
  obtain ⟨V,hV,G,hGn,hGt,hGb,hKg⟩ := total_finitePrefixAlphabet_exists hb
  exact ⟨Y,V,hY,hV,F,G,hFt,hGt,hFa,hGb,by
    rw [pacListWidth_product hFn hGn,hKf,hKg,Nat.cast_mul]⟩

end LeanPapers.DirectSums.Lists
