import LeanPapers.DirectSums.LocalCoverPower
import LeanPapers.DirectSums.CompressionPAC

/-! Turning delayed binary obstructions into ones of every finite width. -/

namespace LeanPapers.DirectSums.Lists

open scoped BigOperators

def relabel {X Y Z : Type} (F : PartialClass X Y) (f : Y → Z) : PartialClass X Z :=
  (fun g x => (g x).map f) '' F

private theorem Nondegenerate.relabel {X Y Z : Type} {F : PartialClass X Y}
    (h : Nondegenerate F) (f : Y → Z) : Nondegenerate (relabel F f) := by
  obtain ⟨g,hg,x,y,hy⟩ := h
  exact ⟨_,⟨g,hg,rfl⟩,x,f y,by simp [hy]⟩

private theorem map_localCover {X Y Z : Type} {F : PartialClass X Y} {S : Finset X}
    {w c : ℕ} (h : LocalCover F S w c) (f : Y → Z) :
    LocalCover (relabel F f) S w c := by
  classical
  obtain ⟨L,hL,hW,hfit⟩ := h
  let table (t : X → Finset Y) x := (t x).image f
  refine ⟨L.image table,Finset.card_image_le.trans hL,?_ ,?_⟩
  · intro t ht x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.card_image_le.trans (hW u hu x hx)
  · rintro _ ⟨g,hg,rfl⟩
    obtain ⟨u,hu,hufit⟩ := hfit _ hg
    refine ⟨table u,Finset.mem_image_of_mem _ hu,fun x hx z hz => ?_⟩
    cases hG : g x with
    | none => simp [hG] at hz
    | some y =>
      have he : f y = z := by simpa [hG] using hz
      exact Finset.mem_image.mpr ⟨y,hufit x hx y hG,he⟩

private theorem pull_localCover {X Y Z : Type} [Fintype Y] {k c : ℕ}
    (F : PartialClass X Y) {S : Finset X} (f : Y → Fin k) (hf : Function.Surjective f)
    (emb : Fin k ↪ Z) (h : LocalCover (relabel F (emb ∘ f)) S (k-1) c)
    (hk : 0 < k) :
    LocalCover F S (Fintype.card Y-1) c := by
  classical
  obtain ⟨L,hL,hW,hfit⟩ := h
  let table (t : X → Finset Z) x := Finset.univ.filter (fun y => emb (f y) ∈ t x)
  refine ⟨L.image table,Finset.card_image_le.trans hL,?_ ,?_⟩
  · intro t ht x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    have hlt : (table u x).card < Fintype.card Y := by
      by_contra! all
      have he : table u x = Finset.univ := Finset.eq_of_subset_of_card_le
        (Finset.subset_univ _) (by simpa using all)
      have huAll : (Finset.univ : Finset (Fin k)).map emb ⊆ u x := by
        intro z hz
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨y,hy⟩ := hf i
        have heY : y ∈ table u x := he.symm ▸ Finset.mem_univ _
        exact hy ▸ (Finset.mem_filter.mp heY).2
      have hcard := Finset.card_le_card huAll
      simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at hcard
      have huWidth := hW u hu x hx
      omega
    omega
  · intro g hg
    obtain ⟨u,hu,hufit⟩ := hfit (fun x => (g x).map (emb ∘ f)) ⟨g,hg,rfl⟩
    refine ⟨table u,Finset.mem_image_of_mem _ hu,fun x hx y hy => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hufit x hx _ (by simp [hy])⟩⟩

private theorem power_short_cover {X Y : Type} {F : PartialClass X Y} {T : ℕ}
    (h : ∀ S : Finset X, S.card ≤ T → S.Nonempty → LocalCover F S 1 (2*S.card))
    (r : ℕ) (S : Finset (PowerSpace X r)) (hS : S.card ≤ T) (hne : S.Nonempty) :
    LocalCover (powerClass F r) S 1 ((2*S.card)^(r+1)) := by
  classical
  induction r with
  | zero => simpa using h S hS hne
  | succ r ih =>
    change Finset (PowerSpace X r × X) at S
    let U := S.image Prod.fst
    let V := S.image Prod.snd
    have hU : U.card ≤ S.card := Finset.card_image_le
    have hV : V.card ≤ S.card := Finset.card_image_le
    have hP := localCover_product
      (ih U (hU.trans hS) (hne.image _))
      (h V (hV.trans hS) (hne.image _))
      (S := S) (fun x hx => Finset.mem_image_of_mem _ hx)
      (fun x hx => Finset.mem_image_of_mem _ hx)
    apply hP.mono (by decide : 1*1 ≤ 1)
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hU) (r+1))
      (Nat.mul_le_mul_left 2 hV)).trans_eq (pow_succ _ (r+1)).symm

instance fintypePowerSpace {X : Type} [Fintype X] : ∀ r, Fintype (PowerSpace X r)
  | 0 => inferInstanceAs (Fintype X)
  | r+1 => @instFintypeProd (PowerSpace X r) X (fintypePowerSpace r) inferInstance

theorem card_powerSpace {X : Type} [Fintype X] (r : ℕ) :
    Fintype.card (PowerSpace X r) = Fintype.card X^(r+1) := by
  induction r with
  | zero => exact (pow_one _).symm
  | succ r ih =>
    change Fintype.card (PowerSpace X r × X) = _
    rw [Fintype.card_prod,ih]
    exact (pow_succ _ (r+1)).symm


private theorem card_add_one_le_pow_add_one (x r : ℕ) :
    x^(r+1)+1 ≤ (x+1)^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hmul := Nat.mul_le_mul_right (x+1) ih
    rw [pow_succ (x+1) (r+1),pow_succ x (r+1)]
    exact (show x^(r+1)*x+1 ≤ (x^(r+1)+1)*(x+1) by
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega).trans hmul

/-- Relabel an independent power by a surjection onto the smaller local
alphabet, embedded in the eventual global label alphabet. The same
binary block can be recoded at many widths without changing its support size. -/
theorem delayed_power_relabel_with_encoder {X : Type} [Fintype X] {F : PartialClass X Bool} {T p r a k : ℕ}
    (hF : Nondegenerate F)
    (hShort : ∀ S : Finset X, S.card ≤ T → S.Nonempty → LocalCover F S 1 (2*S.card))
    (hHard : ¬LocalCover F Finset.univ 1 ((Fintype.card X+1)^((r+1)*p+r)))
    (hk : 0 < k) (hka : k ≤ a) (hpow : k ≤ 2^(r+1)) :
    ∃ G : PartialClass (PowerSpace X r) (Fin a), Nondegenerate G ∧
      (∀ S : Finset (PowerSpace X r), LocalCover G S k 1) ∧
      (∀ S : Finset (PowerSpace X r), S.card ≤ T → S.Nonempty →
        LocalCover G S 1 ((2*S.card)^(r+1))) ∧
      (¬LocalCover G Finset.univ (k-1) ((Fintype.card (PowerSpace X r)+1)^p)) ∧
      ∃ (encode : PowerSpace Bool r → Fin a) (L : Finset (Fin a)),
        G = relabel (powerClass F r) encode ∧ L.card ≤ k ∧ ∀ z, encode z ∈ L := by
  classical
  let C := PowerSpace Bool r
  have hC : Fintype.card C = 2^(r+1) := by rw [card_powerSpace,Fintype.card_bool]
  have hkle : k ≤ Fintype.card C := hC.symm ▸ hpow
  let f₀ := Fintype.equivFin C
  let f (y : C) : Fin k := ⟨(f₀ y).val % k,Nat.mod_lt _ hk⟩
  have hf : Function.Surjective f := by
    intro i
    refine ⟨f₀.symm (i.castLE hkle),Fin.ext ?_⟩
    simp [f,Nat.mod_eq_of_lt i.isLt]
  let emb : Fin k ↪ Fin a := ⟨Fin.castLE hka,Fin.castLE_injective _⟩
  let G := relabel (powerClass F r) (emb ∘ f)
  refine ⟨G,(hF.powerClass r).relabel (emb ∘ f),?_,?_,?_,?_⟩
  · intro S
    let L : PowerSpace X r → Finset (Fin a) := fun _ => (Finset.univ : Finset (Fin k)).map emb
    refine ⟨{L},by simp,?_,?_⟩
    · intro t ht _ _
      obtain rfl := Finset.mem_singleton.mp ht
      simp [L]
    · rintro _ ⟨g,hg,rfl⟩
      refine ⟨L,by simp,fun x _ y hy => ?_⟩
      cases he : g x with
      | none => simp [he] at hy
      | some z =>
        exact Finset.mem_map.mpr ⟨f z,Finset.mem_univ _,by simpa [he] using hy⟩
  · exact fun S hS hne => map_localCover (power_short_cover hShort r S hS hne) (emb ∘ f)
  · intro h
    have hPull := pull_localCover (powerClass F r) f hf emb h hk
    have hUniv (q : ℕ) : powerGrid (Finset.univ : Finset X) q =
        (Finset.univ : Finset (PowerSpace X q)) := by
      induction q with
      | zero => rfl
      | succ q ih =>
        change powerGrid (Finset.univ : Finset X) q ×ˢ (Finset.univ : Finset X) =
          (Finset.univ : Finset (PowerSpace X q × X))
        rw [ih,Finset.univ_product_univ]
    rw [← hUniv r,hC] at hPull
    have hExtract := localCover_power_extract (a := 2) (by decide) hPull
    apply hHard
    refine hExtract.mono le_rfl ?_
    rw [Finset.card_univ,card_powerSpace,pow_add _ ((r+1)*p) r,pow_mul _ (r+1) p]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_add_one_le_pow_add_one _ _) _)


  · refine ⟨emb ∘ f,Finset.univ.map emb,rfl,by simp,fun z => ?_⟩
    exact Finset.mem_map.mpr ⟨f z,Finset.mem_univ _,rfl⟩

theorem delayed_power_relabel {X : Type} [Fintype X] {F : PartialClass X Bool} {T p r a k : ℕ}
    (hF : Nondegenerate F)
    (hShort : ∀ S : Finset X, S.card ≤ T → S.Nonempty → LocalCover F S 1 (2*S.card))
    (hHard : ¬LocalCover F Finset.univ 1 ((Fintype.card X+1)^((r+1)*p+r)))
    (hk : 0 < k) (hka : k ≤ a) (hpow : k ≤ 2^(r+1)) :
    ∃ G : PartialClass (PowerSpace X r) (Fin a), Nondegenerate G ∧
      (∀ S : Finset (PowerSpace X r), LocalCover G S k 1) ∧
      (∀ S : Finset (PowerSpace X r), S.card ≤ T → S.Nonempty →
        LocalCover G S 1 ((2*S.card)^(r+1))) ∧
      ¬LocalCover G Finset.univ (k-1) ((Fintype.card (PowerSpace X r)+1)^p) := by
  obtain ⟨G,hG,hFull,hS,hHard',_⟩ := delayed_power_relabel_with_encoder hF hShort hHard hk hka hpow
  exact ⟨G,hG,hFull,hS,hHard'⟩

end LeanPapers.DirectSums.Lists
