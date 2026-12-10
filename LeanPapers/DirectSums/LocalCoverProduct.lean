import LeanPapers.DirectSums.Lists

/-! The universal outer bounds for polynomial local cover width (Theorem 5.2). -/

namespace LeanPapers.DirectSums.Lists

universe u v w z

variable {X : Type u} {Y : Type v} {Z : Type w} {V : Type z}

private def joined (f : X → Option Y) (g : Z → Option V) (p : X × Z) : Option (Y × V) :=
  match f p.1, g p.2 with
  | some a, some b => some (a,b)
  | _, _ => none

private theorem joined_eq {f : X → Option Y} {g : Z → Option V}
    {p : X × Z} {q : Y × V} (h : joined f g p = some q) :
    f p.1 = some q.1 ∧ g p.2 = some q.2 := by
  cases hF : f p.1 <;> cases hG : g p.2 <;> simp [joined, hF, hG] at h ⊢
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private theorem LocalCover.raiseCount {F : PartialClass X Y} {S : Finset X} {a n m : ℕ}
    (h : LocalCover F S a n) (hm : n ≤ m) : LocalCover F S a m := by
  obtain ⟨tables, hcard, hwidth, hfit⟩ := h
  exact ⟨tables, hcard.trans hm, hwidth, hfit⟩

/-- Products of width-bounded local covers work on every finite joint support. -/
theorem localCover_product {F : PartialClass X Y} {G : PartialClass Z V}
    {S : Finset (X × Z)} {T : Finset X} {U : Finset Z} {a b n m : ℕ}
    (hFT : LocalCover F T a n) (hGU : LocalCover G U b m)
    (hT : ∀ p ∈ S, p.1 ∈ T) (hU : ∀ p ∈ S, p.2 ∈ U) :
    LocalCover (product F G) S (a*b) (n*m) := by
  classical
  obtain ⟨Ls, hLs, hLwidth, hLfit⟩ := hFT
  obtain ⟨Rs, hRs, hRwidth, hRfit⟩ := hGU
  let table (p : (X → Finset Y) × (Z → Finset V)) (x : X × Z) :=
    p.1 x.1 ×ˢ p.2 x.2
  refine ⟨(Ls ×ˢ Rs).image table, Finset.card_image_le.trans ?_, ?_, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul hLs hRs
  · intro L hL p hp
    obtain ⟨⟨C,D⟩, hCD, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hC,hD⟩ := Finset.mem_product.mp hCD
    change ((C p.1) ×ˢ (D p.2)).card ≤ a*b
    rw [Finset.card_product]
    exact Nat.mul_le_mul (hLwidth C hC p.1 (hT p hp)) (hRwidth D hD p.2 (hU p hp))
  · intro f hf
    obtain ⟨g,hg,h,hh,rfl⟩ := hf
    obtain ⟨C,hC,hCfit⟩ := hLfit g hg
    obtain ⟨D,hD,hDfit⟩ := hRfit h hh
    refine ⟨table (C,D), Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hC,hD⟩), ?_⟩
    intro p hp q hq
    obtain ⟨hleft,hright⟩ := joined_eq (show joined g h p = some q from hq)
    exact Finset.mem_product.mpr ⟨hCfit p.1 (hT p hp) q.1 hleft,
      hDfit p.2 (hU p hp) q.2 hright⟩

theorem polynomialCover_product {F : PartialClass X Y} {G : PartialClass Z V} {a b : ℕ}
    (hF : PolynomialCover F a) (hG : PolynomialCover G b) :
    PolynomialCover (product F G) (a*b) := by
  classical
  obtain ⟨c,d,hc⟩ := hF
  obtain ⟨e,f,he⟩ := hG
  refine ⟨c*e,d+f,?_⟩
  intro S
  let T := S.image Prod.fst
  let U := S.image Prod.snd
  refine (localCover_product (hc T) (he U)
    (fun p hp => Finset.mem_image_of_mem _ hp)
    (fun p hp => Finset.mem_image_of_mem _ hp)).raiseCount ?_
  have hT : T.card ≤ S.card := Finset.card_image_le
  have hU : U.card ≤ S.card := Finset.card_image_le
  calc
    c * (T.card+1)^d * (e * (U.card+1)^f)
        ≤ c * (S.card+1)^d * (e * (S.card+1)^f) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hT) _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hU) _))
    _ = c*e*(S.card+1)^(d+f) := by rw [pow_add, mul_mul_mul_comm]

theorem polynomialCover_projectLeft {F : PartialClass X Y} {G : PartialClass Z V}
    {a : ℕ} (h : PolynomialCover (product F G) a)
    {g : Z → Option V} (hg : g ∈ G) {z₀ : Z} {v₀ : V} (hv : g z₀ = some v₀) :
    PolynomialCover F a := by
  classical
  obtain ⟨c,d,h⟩ := h
  refine ⟨c,d,?_⟩
  intro S
  let T := S ×ˢ ({z₀} : Finset Z)
  obtain ⟨Ls, hLs, hwidth, hfit⟩ := h T
  let table (L : X × Z → Finset (Y × V)) (x : X) := (L (x,z₀)).image Prod.fst
  have grid (x) (hx : x ∈ S) : (x,z₀) ∈ T := Finset.mem_product.mpr ⟨hx, by simp⟩
  refine ⟨Ls.image table, Finset.card_image_le.trans ?_, ?_, ?_⟩
  · simpa [T, Finset.card_product] using hLs
  · intro C hC x hx
    obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hC
    exact Finset.card_image_le.trans (hwidth L hL (x,z₀) (grid x hx))
  · intro f hf
    obtain ⟨L,hL,hfit⟩ := hfit (joined f g) ⟨f,hf,g,hg,rfl⟩
    refine ⟨table L, Finset.mem_image_of_mem _ hL, ?_⟩
    intro x hx y hy
    have hmem := hfit (x,z₀) (grid x hx) (y,v₀) (by simp [joined, hy, hv])
    exact Finset.mem_image_of_mem Prod.fst hmem

theorem polynomialCover_projectRight {F : PartialClass X Y} {G : PartialClass Z V}
    {a : ℕ} (h : PolynomialCover (product F G) a)
    {f : X → Option Y} (hf : f ∈ F) {x₀ : X} {y₀ : Y} (hy : f x₀ = some y₀) :
    PolynomialCover G a := by
  classical
  obtain ⟨c,d,h⟩ := h
  refine ⟨c,d,?_⟩
  intro S
  let T := ({x₀} : Finset X) ×ˢ S
  obtain ⟨Ls, hLs, hwidth, hfit⟩ := h T
  let table (L : X × Z → Finset (Y × V)) (z : Z) := (L (x₀,z)).image Prod.snd
  have grid (z) (hz : z ∈ S) : (x₀,z) ∈ T := Finset.mem_product.mpr ⟨by simp, hz⟩
  refine ⟨Ls.image table, Finset.card_image_le.trans ?_, ?_, ?_⟩
  · simpa [T, Finset.card_product] using hLs
  · intro C hC z hz
    obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hC
    exact Finset.card_image_le.trans (hwidth L hL (x₀,z) (grid z hz))
  · intro g hg
    obtain ⟨L,hL,hfit⟩ := hfit (joined f g) ⟨f,hf,g,hg,rfl⟩
    refine ⟨table L, Finset.mem_image_of_mem _ hL, ?_⟩
    intro z hz v hv
    have hmem := hfit (x₀,z) (grid z hz) (y₀,v) (by simp [joined, hy, hv])
    exact Finset.mem_image_of_mem Prod.snd hmem

/-- The product threshold lies between the maximum and product of the marginals. -/
theorem polynomialCover_bounds {F : PartialClass X Y} {G : PartialClass Z V}
    {a b c : ℕ} (hF : ExactPolynomialCover F a) (hG : ExactPolynomialCover G b)
    (hprod : ExactPolynomialCover (product F G) c)
    {f : X → Option Y} (hf : f ∈ F) {x₀ : X} {y₀ : Y} (hy : f x₀ = some y₀)
    {g : Z → Option V} (hg : g ∈ G) {z₀ : Z} {v₀ : V} (hv : g z₀ = some v₀) :
    max a b ≤ c ∧ c ≤ a*b :=
  ⟨max_le (hF.2.2 _ hprod.1 (polynomialCover_projectLeft hprod.2.1 hg hv))
      (hG.2.2 _ hprod.1 (polynomialCover_projectRight hprod.2.1 hf hy)),
    hprod.2.2 _ (Nat.mul_pos hF.1 hG.1) (polynomialCover_product hF.2.1 hG.2.1)⟩

end LeanPapers.DirectSums.Lists
