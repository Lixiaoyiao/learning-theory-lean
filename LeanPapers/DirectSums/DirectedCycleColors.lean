import LeanPapers.DirectSums.DirectedGirth

/-! Directed-distance pair colors for recording an index from a directed cycle. -/

namespace LeanPapers.DirectSums

namespace SeedWalk

theorem split_last {X : Type} {R : X → X → Prop} {n : ℕ} {x y : X}
    (p : SeedWalk R (n+1) x y) : ∃ z, SeedWalk R n x z ∧ R z y := by
  induction n generalizing x y with
  | zero =>
    cases p with
    | @cons m x u y h p =>
      cases p
      exact ⟨x,.nil _,h⟩
  | succ n ih =>
    cases p with
    | @cons m x u y h p =>
      obtain ⟨z,q,hz⟩ := ih p
      exact ⟨z,.cons h q,hz⟩

end SeedWalk

private def reachesWithin {X : Type} (arc : X → X → Prop) (r : ℕ) (x y : X) : Prop :=
  ∃ n, n ≤ r ∧ SeedWalk arc n x y

private theorem march_outside_radius {X V : Type} {arc : X → X → Prop} {R : V → V → Prop}
    (embed : V → X) (hEmbed : ∀ x y, R x y → arc (embed x) (embed y))
    (x : X) (r : ℕ) {n : ℕ} {u v : V} (walk : SeedWalk R n u v)
    (hU : reachesWithin arc r x (embed u)) (hV : ¬reachesWithin arc r x (embed v)) :
    ∃ z : V, SeedWalk arc (r+1) x (embed z) ∧ ¬reachesWithin arc r x (embed z) := by
  induction walk with
  | nil => exact False.elim (hV hU)
  | @cons n u w v hArc rest ih =>
    by_cases hw : reachesWithin arc r x (embed w)
    · exact ih hw hV
    · obtain ⟨n,hn,p⟩ := hU
      have hpath := p.append (.cons (hEmbed u w hArc) (.nil _))
      have he : n+1 = r+1 := by
        by_contra hn'
        exact hw ⟨n+1,by omega,hpath⟩
      exact ⟨w,he ▸ hpath,hw⟩

/-- Unordered pair color from the first positive directed distance within
the palette size, taking the default color when both directions are farther. -/
noncomputable def distanceColor {X : Type} (arc : X → X → Prop) {m : ℕ}
    (default : Fin m) (x y : X) : Fin m := by
  classical
  let hits (c : ℕ) := c < m ∧
    (reachesWithin arc (c+1) x y ∨ reachesWithin arc (c+1) y x)
  exact if h : ∃ c, hits c then ⟨Nat.find h,(Nat.find_spec h).1⟩ else default

theorem distanceColor_symm {X : Type} (arc : X → X → Prop) {m : ℕ}
    (default : Fin m) (x y : X) :
    distanceColor arc default x y = distanceColor arc default y x := by
  classical
  simp only [distanceColor,or_comm]

/-- Every positive closed walk contains a pair of each color. The walk
may live in a restricted domain mapped into the ambient digraph. -/
theorem closed_walk_has_distance_colors {X V : Type} {arc : X → X → Prop} {R : V → V → Prop}
    {m n : ℕ} (default color : Fin m) (embed : V → X)
    (hEmbed : ∀ x y, R x y → arc (embed x) (embed y))
    (hGirth : ∀ r, 0 < r → r ≤ 2*m → ∀ x, ¬SeedWalk arc r x x)
    {x : V} (walk : SeedWalk R (n+1) x x) :
    ∃ y : V, embed x ≠ embed y ∧ distanceColor arc default (embed x) (embed y) = color := by
  classical
  obtain ⟨z,hBefore,hEdge⟩ := walk.split_last
  have hOut : ¬reachesWithin arc color.val (embed x) (embed z) := by
    rintro ⟨k,hk,hp⟩
    have hlt := color.isLt
    exact hGirth (k+1) (by omega) (by omega) (embed x)
      (hp.append (.cons (hEmbed z x hEdge) (.nil _)))
  obtain ⟨y,hy,hMin⟩ := march_outside_radius embed hEmbed (embed x) color.val hBefore
    ⟨0,Nat.zero_le _,SeedWalk.nil _⟩ hOut
  have hne : embed x ≠ embed y := by
    intro h
    apply hMin
    rw [← h]
    exact ⟨0,Nat.zero_le _,SeedWalk.nil _⟩
  have hBack : ¬reachesWithin arc (color.val+1) (embed y) (embed x) := by
    rintro ⟨k,hk,hp⟩
    have hlt := color.isLt
    exact hGirth (color.val+1+k) (by omega) (by omega) (embed x) (hy.append hp)
  refine ⟨y,hne,?_⟩
  let hit (c : ℕ) := c < m ∧
    (reachesWithin arc (c+1) (embed x) (embed y) ∨ reachesWithin arc (c+1) (embed y) (embed x))
  have hHit : ∃ c, hit c := ⟨color.val,color.isLt,Or.inl ⟨_,le_rfl,hy⟩⟩
  have hmin : Nat.find hHit = color.val := by
    refine le_antisymm (Nat.find_min' hHit ⟨color.isLt,Or.inl ⟨_,le_rfl,hy⟩⟩) ?_
    by_contra! h
    rcases (Nat.find_spec hHit).2 with ⟨k,hk,hpath⟩ | ⟨k,hk,hpath⟩
    · exact hMin ⟨k,by omega,hpath⟩
    · exact hBack ⟨k,by omega,hpath⟩
  unfold distanceColor
  rw [dif_pos hHit]
  exact Fin.ext hmin

end LeanPapers.DirectSums
