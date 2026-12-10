import LeanPapers.LowRankCuts.DNFBlockerInclusion
import LeanPapers.LowRankCuts.TribesSpectrum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Nat.Choose.Cast

/-! The exact Turán lower bound for conflicting terms in §6.2. -/

namespace LeanPapers.LowRankCuts

open scoped Classical BigOperators Sym2

noncomputable section

theorem Conjunction.compatible_iff_values_agree {I : Type*} (a b : Conjunction I) :
    a.Compatible b ↔ ∀ x ∈ a.support, x ∈ b.support → a.value x = b.value x := by
  classical
  constructor
  · rintro ⟨z,hz,hz'⟩ x hx hx'
    exact (hz x hx).symm.trans (hz' x hx')
  · intro h
    let z (x : I) := if x ∈ a.support then a.value x else b.value x
    refine ⟨z,fun x hx => if_pos hx,fun x hx => ?_⟩
    by_cases ha : x ∈ a.support
    · exact (if_pos ha).trans (h x ha hx)
    · exact if_neg ha

/-- The graph on indexed terms, with an edge for joint satisfiability. -/
def compatibilityGraph {I A : Type*} (terms : A → Conjunction I) : SimpleGraph A where
  Adj i j := i ≠ j ∧ (terms i).Compatible (terms j)
  symm := by
    rintro i j ⟨h,⟨z,hz,hz'⟩⟩
    exact ⟨h.symm,⟨z,hz',hz⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def ambiguityCount {I A : Type*} [Fintype A] (terms : A → Conjunction I) (z : Cube I) : ℕ :=
  (Finset.univ.filter (fun i => (terms i).holds z)).card

theorem compatibilityGraph_cliqueFree {I A : Type*} [Fintype A] (terms : A → Conjunction I)
    {t : ℕ} (ht : ∀ z, ambiguityCount terms z ≤ t) : (compatibilityGraph terms).CliqueFree (t+1) := by
  classical
  intro C hC
  let z (x : I) := if hx : ∃ i ∈ C, x ∈ (terms i).support
    then (terms hx.choose).value x else false
  have hz (i : A) (hi : i ∈ C) : (terms i).holds z := by
    intro x hx
    have hFind : ∃ ii ∈ C, x ∈ (terms ii).support := ⟨i,hi,hx⟩
    change (if hh : ∃ ii ∈ C, x ∈ (terms ii).support then (terms hh.choose).value x else false) = _
    rw [dif_pos hFind]
    by_cases he : hFind.choose = i
    · rw [he]
    · exact (Conjunction.compatible_iff_values_agree _ _).mp
        (hC.isClique hFind.choose_spec.1 hi he).2 x hFind.choose_spec.2 hx
  have hc : C.card ≤ ambiguityCount terms z := Finset.card_le_card
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz i hi⟩)
  have hcard := hC.card_eq
  have hb := ht z
  omega

private theorem edges_add_edges_compl {A : Type*} [Fintype A] (G : SimpleGraph A) :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card A).choose 2 := by
  classical
  have hE : (G ⊔ Gᶜ).edgeFinset = (⊤ : SimpleGraph A).edgeFinset :=
    SimpleGraph.edgeFinset_inj.mpr sup_compl_eq_top
  rw [← Finset.card_union_of_disjoint (SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right),
    ← SimpleGraph.edgeFinset_sup,hE,SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

/-- For M chosen terms with pointwise ambiguity at most t, the exact
unrounded Turán lower bound includes the subtraction M/2. -/
theorem conflicts_turan_lower {I A : Type*} [Fintype A] (terms : A → Conjunction I)
    {t : ℕ} (ht : 0 < t) (hAmb : ∀ z, ambiguityCount terms z ≤ t) :
    (Fintype.card A : ℝ)^2 / (2*(t:ℝ)) - (Fintype.card A : ℝ)/2 ≤
      ((compatibilityGraph terms)ᶜ.edgeFinset.card : ℝ) := by
  classical
  let G := compatibilityGraph terms
  let M := Fintype.card A
  have hC := compatibilityGraph_cliqueFree terms hAmb
  have hT : G.edgeFinset.card ≤ (SimpleGraph.turanGraph M t).edgeFinset.card :=
    hC.card_edgeFinset_le.trans_eq SimpleGraph.card_edgeFinset_turanGraph.symm
  have hn := (Nat.mul_le_mul_left (2*t) hT).trans
    (SimpleGraph.mul_card_edgeFinset_turanGraph_le (n := M) (r := t))
  have htr : (0:ℝ) < t := by exact_mod_cast ht
  have hmR : (2:ℝ)*(t:ℝ)*(G.edgeFinset.card:ℝ) ≤ ((t:ℝ)-1)*(M:ℝ)^2 := by
    have h1 : 1 ≤ t := ht
    have hCast : (2:ℝ)*(t:ℝ)*(G.edgeFinset.card:ℝ) ≤ ((t-1:ℕ):ℝ)*(M:ℝ)^2 := by
      exact_mod_cast hn
    simpa only [Nat.cast_sub h1,Nat.cast_one] using hCast
  have htotal : (G.edgeFinset.card : ℝ) + (Gᶜ.edgeFinset.card : ℝ) =
      (M:ℝ)*((M:ℝ)-1)/2 := by
    rw [← Nat.cast_choose_two]
    exact_mod_cast edges_add_edges_compl G
  have hp : 0 < 2 * (t:ℝ) := by positivity
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  change (M:ℝ)^2 ≤ ((Gᶜ.edgeFinset.card : ℝ) + (M:ℝ)/2) * (2*(t:ℝ))
  nlinarith [congrArg (fun x : ℝ => 2*(t:ℝ)*x) htotal]

/-- The native term occupying one block of Tribes. -/
def nativeTribesTerm (m w : ℕ) (i : Fin m) : Conjunction (Fin m × Fin w) :=
  ⟨Finset.univ.filter (fun x => x.1 = i),fun _ => true⟩

theorem nativeTribesTerm_holds {m w : ℕ} (i : Fin m) (z : Cube (Fin m × Fin w)) :
    (nativeTribesTerm m w i).holds z ↔ tribesRow z i = fun _ => true := by
  constructor
  · intro h
    funext j
    exact h (i,j) (by simp [nativeTribesTerm])
  · intro h x hx
    have hi : x.1 = i := (Finset.mem_filter.mp hx).2
    have he : x = (i,x.2) := Prod.ext hi rfl
    rw [he]
    exact congrFun h x.2

theorem nativeTribes_representation (m w : ℕ) :
    dnfSign Finset.univ (fun i => (nativeTribesTerm m w i).holds) = tribesSigned := by
  funext z
  simp [dnfSign,tribesSigned,nativeTribesTerm_holds]

/-- At ambiguity t=m, the original m terms present Tribes exactly and
have no incompatible pairs. All m terms fire at the all-true input. -/
theorem nativeTribes_no_conflicts_at_full_ambiguity (m w : ℕ) :
    (∀ z, ambiguityCount (nativeTribesTerm m w) z ≤ m) ∧
    ambiguityCount (nativeTribesTerm m w) (fun _ => true) = m ∧
    (compatibilityGraph (nativeTribesTerm m w))ᶜ.edgeFinset.card = 0 := by
  classical
  have htrue (i : Fin m) : (nativeTribesTerm m w i).holds (fun _ => true) := fun _ _ => rfl
  refine ⟨fun z => (Finset.card_filter_le _ _).trans (by simp),by simp [ambiguityCount,htrue],?_⟩
  have hTop : compatibilityGraph (nativeTribesTerm m w) = ⊤ := by
    ext i j
    exact ⟨And.left,fun h => ⟨h,⟨fun _ => true,htrue i,htrue j⟩⟩⟩
  simp [hTop]

end

end LeanPapers.LowRankCuts

