import LeanPapers.DirectSums.DelayedPowerCover
import Mathlib.Data.Fin.Tuple.Basic

/-! Routing samples from powered blocks using one record per coordinate
or two records carrying a prescribed palette color. -/

namespace LeanPapers.DirectSums.Lists

structure BlockRouter {X Y : Type} (F : PartialClass X Y) (records palette width : ℕ) where
  full : Finset Y
  full_card : full.card ≤ width
  full_fit : ∀ f ∈ F, ∀ x y, f x = some y → y ∈ full
  predict : (Fin records → (X × Y) × Bool) → X → Y
  color : Fin records → X → X → Fin palette
  route : ∀ (I : Type) [Fintype I] [Nonempty I] (s : I → X × Y),
    (∃ f ∈ F, ∀ i, f (s i).1 = some (s i).2) →
    (∃ take : Fin records → I, ∃ bits : Fin records → Bool,
      ∀ q, predict (fun i => (s (take i),bits i)) (s q).1 = (s q).2) ∨
    ∃ i, ∀ c : Fin palette, ∃ p q : I, color i (s p).1 (s q).1 = c

namespace BlockRouter

private def coordinates {X : Type} : (r : ℕ) → PowerSpace X r → Fin (r+1) → X
  | 0,x => fun _ => x
  | r+1,x => Fin.snoc (coordinates r x.1) x.2

private def fromCoord {X : Type} : (r : ℕ) → (Fin (r+1) → X) → PowerSpace X r
  | 0,x => x 0
  | r+1,x => (fromCoord r (Fin.init x),x (Fin.last _))

private theorem fromCoord_coordinates {X : Type} (r : ℕ) (x : PowerSpace X r) :
    fromCoord r (coordinates r x) = x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let q : Fin (r+2) → X := Fin.snoc (coordinates r x.1) x.2
    change (fromCoord r (Fin.init q),q (Fin.last _)) = x
    dsimp only [q]
    simp only [Fin.init_snoc,ih,Fin.snoc_last,Prod.eta]

private theorem power_realization {X Y : Type} {F : PartialClass X Y} (r : ℕ)
    {f : PowerSpace X r → Option (PowerSpace Y r)} (hf : f ∈ powerClass F r) :
    ∃ g : Fin (r+1) → (X → Option Y), (∀ i, g i ∈ F) ∧
      ∀ x y, f x = some y → ∀ i, g i (coordinates r x i) = some (coordinates r y i) := by
  induction r with
  | zero => exact ⟨fun _ => f,fun _ => hf,fun _ _ hf _ => hf⟩
  | succ r ih =>
    obtain ⟨g,hg,h,hH,rfl⟩ := hf
    obtain ⟨G,hG,hFit⟩ := ih hg
    refine ⟨Fin.snoc G h,?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa only [Fin.snoc_last] using hH
      · simpa only [Fin.snoc_castSucc] using hG i
    · intro x y hy i
      change pairLabels (g x.1) (h x.2) = some y at hy
      have he : g x.1 = some y.1 ∧ h x.2 = some y.2 := by
        rcases h₁ : g x.1 with _ | a <;> rcases h₂ : h x.2 with _ | b <;> simp [pairLabels,h₁,h₂] at hy ⊢
        exact ⟨congrArg Prod.fst (Option.some.inj hy),congrArg Prod.snd (Option.some.inj hy)⟩
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa only [coordinates,Fin.snoc_last] using he.2
      · simpa only [coordinates,Fin.snoc_castSucc] using hFit _ _ he.1 i

/-- Uniform record routing survives coordinatewise powering and any
fixed relabeling of the defined product labels. -/
noncomputable def of_binary_power {X Y : Type} {F : PartialClass X Bool}
    {r palette width : ℕ} (predict : X × Bool → X → Bool)
    (color : X → X → Fin palette) (encode : PowerSpace Bool r → Y)
    (full : Finset Y) (hCard : full.card ≤ width) (hFull : ∀ z, encode z ∈ full)
    (hRoute : ∀ (S : Finset (X × Bool)), S.Nonempty → Represents F S →
      (∃ r ∈ S, ∀ t ∈ S, predict r t.1 = t.2) ∨
      ∀ c : Fin palette, ∃ r ∈ S, ∃ t ∈ S, color r.1 t.1 = c) :
    BlockRouter (relabel (powerClass F r) encode) (r+1) palette width := by
  classical
  let dec (records : Fin (r+1) → (PowerSpace X r × Y) × Bool) (x : PowerSpace X r) :=
    encode (fromCoord r (fun i =>
      predict (coordinates r (records i).1.1 i,(records i).2) (coordinates r x i)))
  let col (i : Fin (r+1)) (x y : PowerSpace X r) := color (coordinates r x i) (coordinates r y i)
  refine ⟨full,hCard,?_,dec,col,?_⟩
  · rintro _ ⟨g,_,rfl⟩ x y hy
    rcases hg : g x with _ | z
    · simp [hg] at hy
    · have ht : encode z = y := by simpa [hg] using hy
      exact ht ▸ hFull z
  · intro I _ _ s h
    obtain ⟨_,⟨f,hf,rfl⟩,hlabel⟩ := h
    have raw (q : I) : ∃ t, f (s q).1 = some t ∧ encode t = (s q).2 := by
      cases hv : f (s q).1 with
      | none =>
        have hbad := hlabel q
        simp [hv] at hbad
      | some t => exact ⟨t,rfl,by simpa [hv] using hlabel q⟩
    choose rawLabel hRaw hEncode using raw
    obtain ⟨g,hg,hfit⟩ := power_realization r hf
    let proj (i : Fin (r+1)) (q : I) : X × Bool :=
      (coordinates r (s q).1 i,coordinates r (rawLabel q) i)
    let sample (i : Fin (r+1)) := Finset.univ.image (proj i)
    have hRep (i : Fin (r+1)) : Represents F (sample i) := by
      refine ⟨g i,hg i,fun row hrow => ?_⟩
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hrow
      exact hfit _ _ (hRaw q) i
    by_cases hGood : ∀ i, ∃ q : I, ∀ t, predict (proj i q) (proj i t).1 = (proj i t).2
    · choose take ht using hGood
      refine Or.inl ⟨take,fun i => (proj i (take i)).2,fun q => ?_⟩
      have hv : (fun i => predict (proj i (take i)) (proj i q).1) = coordinates r (rawLabel q) :=
        funext (ht · q)
      change encode (fromCoord r (fun i => predict (proj i (take i)) (proj i q).1)) = _
      rw [hv,fromCoord_coordinates,hEncode]
    · obtain ⟨i,hn⟩ := not_forall.mp hGood
      have hold := hRoute (sample i) (Finset.univ_nonempty.image _) (hRep i)
      refine Or.inr ⟨i,fun c => ?_⟩
      rcases hold with ⟨z,hz,hzFit⟩ | hColors
      · obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hz
        exact False.elim (hn ⟨q,fun t => hzFit _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
      · obtain ⟨x,hx,y,hy,hc⟩ := hColors c
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hy
        exact ⟨p,q,hc⟩

end BlockRouter

end LeanPapers.DirectSums.Lists
