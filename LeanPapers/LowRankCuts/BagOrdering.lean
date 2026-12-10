import LeanPapers.LowRankCuts.RegularCutRank
import LeanPapers.LowRankCuts.BagPercolation
import LeanPapers.LowRankCuts.EnergyCertificate

/-! Degree of the bag-intersection graph and the crossing-cluster cap. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def bagIntersects (bag : I → Finset I) (u v : I) : Prop := u ≠ v ∧ (bag u ∩ bag v).Nonempty

/-- The degree of the graph on bags is at most the square of the maximum
closed-neighborhood size. -/
theorem bagIntersects_degree_le (bag : I → Finset I) (d : ℕ)
    (hsym : ∀ u v, u ∈ bag v ↔ v ∈ bag u) (hcard : ∀ u, (bag u).card ≤ d) (u : I) :
    Fintype.card {v // bagIntersects bag u v} ≤ d^2 := by
  let W := (bag u).biUnion bag
  have hW (v : {v // bagIntersects bag u v}) : v.1 ∈ W := by
    obtain ⟨i, hi⟩ := v.2.2
    have h := Finset.mem_inter.mp hi
    exact Finset.mem_biUnion.mpr ⟨i, h.1, (hsym _ _).mp h.2⟩
  let f (v : {v // bagIntersects bag u v}) : ↥W := ⟨v.1,hW v⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun x : ↥W => x.1) h)
  have hb : W.card ≤ (bag u).card * d := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i ∈ bag u, d := Finset.sum_le_sum (fun i _ => hcard i)
      _ = _ := by simp [Nat.mul_comm]
  calc
    _ ≤ W.card := by simpa using Fintype.card_le_of_injective f hf
    _ ≤ (bag u).card*d := hb
    _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul_right d (hcard u)

def observedClosedBag {m : ℕ} (f : Cube I → ℝ) (z w : EnergyTape I m) (η τ : ℝ) (v : I) : Finset I :=
  insert v (observedNeighbors (graphUpper f z η) (graphLower f w η) τ v)

theorem observedClosedBag_symm {m : ℕ} (f : Cube I → ℝ) (z w : EnergyTape I m) (η τ : ℝ)
    (u v : I) : u ∈ observedClosedBag f z w η τ v ↔ v ∈ observedClosedBag f z w η τ u := by
  by_cases h : u = v
  · subst v
    rfl
  unfold observedClosedBag observedNeighbors
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    h, Ne.symm h, false_or]
  simpa [h, Ne.symm h] using observedPair_symm f z w η τ v u

theorem observedBagIntersection_degree {m : ℕ} (f : Cube I → ℝ) (z w : EnergyTape I m) (η τ : ℝ)
    (d : ℕ) (hd : ∀ u, (observedNeighbors (graphUpper f z η) (graphLower f w η) τ u).card ≤ d) (u : I) :
    Fintype.card {v // bagIntersects (observedClosedBag f z w η τ) u v} ≤ (d+1)^2 := by
  apply bagIntersects_degree_le _ _ (observedClosedBag_symm f z w η τ) _ u
  intro v
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hd v))

def prefixIndices (pos : I → ℕ) (j : ℕ) : Finset I := Finset.univ.filter (fun v => pos v < j)

def contiguousBlock (pos : I → ℕ) (B : Finset I) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, ∀ t, pos u ≤ pos t → pos t ≤ pos v → t ∈ B

def crossesPosition (pos : I → ℕ) (j : ℕ) (B : Finset I) : Prop :=
  ∃ u ∈ B, ∃ v ∈ B, pos u < j ∧ j ≤ pos v

omit [Fintype I] [DecidableEq I] in
theorem disjoint_contiguous_cannot_both_cross (pos : I → ℕ) (j : ℕ) (A B : Finset I)
    (hA : contiguousBlock pos A) (hB : contiguousBlock pos B) (hAB : Disjoint A B)
    (ha : crossesPosition pos j A) (hb : crossesPosition pos j B) : False := by
  obtain ⟨u, hu, v, hv, h₁, h₂⟩ := ha
  obtain ⟨x, hx, y, hy, h₃, h₄⟩ := hb
  by_cases h : pos v ≤ pos y
  · exact Finset.disjoint_left.mp hAB hv (hB x hx y hy v (by omega) h)
  · exact Finset.disjoint_left.mp hAB (hA u hu v hv y (by omega) (by omega)) hy

theorem crossingMode_crosses_block (pos : I → ℕ) (j : ℕ) (B : Finset I) (s : Cube I)
    (hs : crossingModes (prefixIndices pos j) s) (hB : modeWithin B s) : crossesPosition pos j B := by
  obtain ⟨hL, hR⟩ := hs
  unfold modeWithin at hL hR
  push Not at hL hR
  obtain ⟨v, hv, hvr⟩ := hL
  obtain ⟨u, hu, hul⟩ := hR
  have h₁ : pos u < j := by
    have huL : u ∈ prefixIndices pos j := by simpa only [Finset.mem_compl, not_not] using hul
    exact (Finset.mem_filter.mp huL).2
  have h₂ : j ≤ pos v := le_of_not_gt (fun h => hvr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  exact ⟨u, hB u hu, v, hB v hv, h₁, h₂⟩

/-- Claim B.13(1) for the sampled block order. A nonzero mode supplies a
center in its cluster support and a block containing its whole mode.
Every crossing mode uses the unique split block. -/
theorem crossingCharge_le_of_blocks {J B : Type*} [Fintype J] [DecidableEq J]
    (pos : I → ℕ) (cut : ℕ) (block center : B → Finset I)
    (hdisj : ∀ b b', b ≠ b' → Disjoint (block b) (block b'))
    (hcontig : ∀ b, contiguousBlock pos (block b)) (r K : ℕ)
    (hsize : ∀ b, (center b).card ≤ K) (a : J → Cube I → ℂ) (S : J → Finset I)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ S i)).card ≤ r)
    (howner : ∀ i s, a i s ≠ 0 → ∃ b, ∃ v ∈ center b, v ∈ S i ∧ modeWithin (block b) s) :
    (∑ i, crossingCharge (prefixIndices pos cut) (a i)) ≤ (K*r:ℕ) := by
  let G := Finset.univ.filter (fun i => hasCrossingMode (prefixIndices pos cut) (a i))
  have heq : (∑ i, crossingCharge (prefixIndices pos cut) (a i)) = (G.card:ℝ) := by
    unfold crossingCharge G
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  rw [heq]
  suffices hG : G.card ≤ K*r by exact_mod_cast hG
  by_cases hn : G.Nonempty
  · have hB (i : J) (hi : i ∈ G) : ∃ b, crossesPosition pos cut (block b) ∧ ∃ v ∈ center b, v ∈ S i := by
      obtain ⟨s, hcross, ha⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨b, v, hv, hvs, hB⟩ := howner i s ha
      exact ⟨b, crossingMode_crosses_block pos cut (block b) s hcross hB, v, hv, hvs⟩
    obtain ⟨i₀, hi₀⟩ := hn
    obtain ⟨b, hb, _⟩ := hB i₀ hi₀
    let A (v : I) := Finset.univ.filter (fun i => v ∈ S i)
    have hsub : G ⊆ (center b).biUnion A := by
      intro i hi
      obtain ⟨b', hb', v, hv, hvs⟩ := hB i hi
      have he : b = b' := by
        by_contra hne
        exact disjoint_contiguous_cannot_both_cross pos cut (block b) (block b')
          (hcontig b) (hcontig b') (hdisj b b' hne) hb hb'
      exact Finset.mem_biUnion.mpr ⟨v, he ▸ hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvs⟩⟩
    calc
      _ ≤ ((center b).biUnion A).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ center b, (A v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ center b, r := Finset.sum_le_sum (fun v _ => hread v)
      _ = (center b).card*r := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right r (hsize b)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _

end
end LeanPapers.LowRankCuts
