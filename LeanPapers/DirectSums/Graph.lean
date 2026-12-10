import LeanPapers.DirectSums.Natarajan
import Mathlib.Data.Fin.SuccPred
import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Graph dimension of products

Graph shattering is VC shattering of the success indicators on labeled
inputs. The lower bounds use one marginal witness or anchored witnesses
on independent coordinate axes.
-/

namespace LeanPapers.DirectSums

open scoped BigOperators

universe u v w z

variable {X : Type u} {Y : Type v}

/-- The prescribed labels are fixed, and every pattern of success and
failure relative to those labels is realized. -/
def GraphShatters {I : Type w} (F : Set (X → Y)) (x : I → X) : Prop :=
  ∃ y : I → Y, ∀ b : I → Bool, ∃ f ∈ F, ∀ i, (f (x i) = y i ↔ b i = true)

/-- Exact finite graph dimension, with the lower bound given by a witness. -/
def HasGraphDim (F : Set (X → Y)) (d : ℕ) : Prop :=
  (∃ x : Fin d → X, GraphShatters F x) ∧
    ∀ (m : ℕ) (x : Fin m → X), GraphShatters F x → m ≤ d

theorem GraphShatters.injective {I : Type w} {F : Set (X → Y)} {x : I → X}
    (h : GraphShatters F x) : Function.Injective x := by
  classical
  obtain ⟨y, h⟩ := h
  intro i j hij
  by_contra hne
  obtain ⟨f, _, hf⟩ := h (fun _ => true)
  have hy : y i = y j :=
    ((hf i).mpr rfl).symm.trans ((congrArg f hij).trans ((hf j).mpr rfl))
  obtain ⟨g, _, hg⟩ := h (fun k => decide (k = i))
  have hgi : g (x i) = y i := (hg i).mpr (by simp)
  have hgj : g (x j) = y j := (congrArg g hij).symm.trans (hgi.trans hy)
  have := (hg j).mp hgj
  simp [Ne.symm hne] at this

private theorem graphReindex {I : Type z} {J : Type w} {F : Set (X → Y)}
    {x : J → X} (h : GraphShatters F x) (e : I ≃ J) :
    GraphShatters F (x ∘ e) := by
  obtain ⟨y, h⟩ := h
  refine ⟨y ∘ e, ?_⟩
  intro b
  obtain ⟨f, hf, hc⟩ := h (b ∘ e.symm)
  exact ⟨f, hf, fun i => by simpa [Function.comp_def] using hc (e i)⟩

/-- Holding the first labeled input correct preserves shattering on the rest. -/
theorem GraphShatters.pin {F : Set (X → Y)} {d : ℕ} {x : Fin (d+1) → X}
    (h : GraphShatters F x) :
    ∃ y, GraphShatters (natSlice F (x 0) y) (x ∘ Fin.succ) := by
  obtain ⟨y, h⟩ := h
  refine ⟨y 0, y ∘ Fin.succ, ?_⟩
  intro b
  obtain ⟨f, hf, hall⟩ := h (Fin.cases true b)
  refine ⟨f, ⟨hf, (hall 0).mpr rfl⟩, ?_⟩
  intro i
  simpa using hall i.succ

variable {r : ℕ} {A : Fin r → Type u} {B : Fin r → Type v}

/-- Any one factor's graph-shattered set embeds in the product. -/
theorem graph_marginal_witness {F : ∀ i, Set (A i → B i)} {i : Fin r} {m : ℕ}
    {x : Fin m → A i} (h : GraphShatters (F i) x)
    (p : ∀ j, A j) (g : ∀ j, A j → B j) (hg : ∀ j, g j ∈ F j) :
    ∃ z : Fin m → (∀ j, A j), GraphShatters (natProduct F) z := by
  classical
  obtain ⟨y, h⟩ := h
  refine ⟨fun k => Function.update p i (x k),
    fun k => Function.update (fun j => g j (p j)) i (y k), ?_⟩
  intro b
  obtain ⟨f, hf, hc⟩ := h b
  let c := Function.update g i f
  have hci : ∀ j, c j ∈ F j := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simpa [c] using hf
    · simpa [c, Function.update_of_ne hj] using hg j
  refine ⟨fun z j => c j (z j), ⟨c, hci, fun _ _ => rfl⟩, ?_⟩
  intro k
  constructor
  · intro hk
    apply (hc k).mp
    simpa [c] using congrFun hk i
  · intro hk
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simpa [c] using (hc k).mpr hk
    · simp [c, Function.update_of_ne hj]

/-- Anchored graph witnesses combine along the independent product axes. -/
theorem graph_anchored_witness {F : ∀ i, Set (A i → B i)}
    (d : Fin r → ℕ) (p : ∀ i, A i) (a : ∀ i, B i)
    (x : ∀ i, Fin (d i) → A i)
    (h : ∀ i, GraphShatters (natSlice (F i) (p i) (a i)) (x i)) :
    ∃ z : Fin (∑ i, d i) → (∀ j, A j), GraphShatters (natProduct F) z := by
  classical
  choose y hall using h
  have hs : GraphShatters (natProduct F)
      (fun k : Σ i : Fin r, Fin (d i) => Function.update p k.1 (x k.1 k.2)) := by
    refine ⟨fun k => Function.update a k.1 (y k.1 k.2), ?_⟩
    intro b
    choose g hg hc using fun i => hall i (fun k => b ⟨i, k⟩)
    refine ⟨fun z i => g i (z i), ⟨g, fun i => (hg i).1, fun _ _ => rfl⟩, ?_⟩
    intro ⟨i,k⟩
    constructor
    · intro heq
      apply (hc i k).mp
      simpa using congrFun heq i
    · intro hi
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simpa using (hc j k).mpr hi
      · simpa [Function.update_of_ne hj] using (hg j).2
  let e : Fin (∑ i, d i) ≃ (Σ i : Fin r, Fin (d i)) :=
    (finCongr (by simp [Fintype.card_sigma])).trans (Fintype.equivFin _).symm
  exact ⟨_, graphReindex hs e⟩

/-- The `r * (d - 1)` lower bound for powers of a class with positive
graph dimension. Here the marginal witness has length `d + 1`. -/
theorem graph_power_pinned_witness {F : Set (X → Y)} {d : ℕ}
    {x : Fin (d+1) → X} (h : GraphShatters F x) (r : ℕ) :
    ∃ z : Fin (r*d) → (Fin r → X), GraphShatters (natProduct (fun _ : Fin r => F)) z := by
  classical
  obtain ⟨y, hy⟩ := h.pin
  have hh := graph_anchored_witness (F := fun _ : Fin r => F)
    (fun _ => d) (fun _ => x 0) (fun _ => y) (fun _ => x ∘ Fin.succ) (fun _ => hy)
  have hsum : (∑ _i : Fin r, d) = r * d := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  obtain ⟨z, hz⟩ := hh
  exact ⟨z ∘ finCongr hsum.symm, graphReindex hz (finCongr hsum.symm)⟩


private noncomputable def successTrace {I : Type*} [Fintype I] [DecidableEq I]
    (F : Set (X → Y)) (x : I → X) (y : I → Y) : Finset (Finset I) := by
  classical
  exact Finset.univ.filter (fun s => ∃ f ∈ F, ∀ i, i ∈ s ↔ f (x i) = y i)

private theorem mem_successTrace {I : Type*} [Fintype I] [DecidableEq I]
    {F : Set (X → Y)} {x : I → X} {y : I → Y} {s : Finset I} :
    s ∈ successTrace F x y ↔ ∃ f ∈ F, ∀ i, i ∈ s ↔ f (x i) = y i := by
  classical
  simp only [successTrace, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem trace_vcDim_le {F : Set (X → Y)} {d m : ℕ}
    (h : HasGraphDim F d) (x : Fin m → X) (y : Fin m → Y) :
    (successTrace F x y).vcDim ≤ d := by
  classical
  apply Finset.sup_le
  intro s hs
  have hsh := Finset.mem_shatterer.mp hs
  let index : ↥s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  apply h.2 s.card (fun i => x (index.symm i).1)
  refine ⟨fun i => y (index.symm i).1, ?_⟩
  intro b
  let t := s.filter (fun i => ∃ h : i ∈ s, b (index ⟨i,h⟩) = true)
  obtain ⟨u, hu, ht⟩ := hsh (Finset.filter_subset _ _ : t ⊆ s)
  obtain ⟨f, hf, hfit⟩ := mem_successTrace.mp hu
  refine ⟨f, hf, ?_⟩
  intro i
  let j := index.symm i
  have ht' : j.1 ∈ u ↔ j.1 ∈ t := by
    calc
      j.1 ∈ u ↔ j.1 ∈ s ∩ u := by simp only [Finset.mem_inter, j.2, true_and]
      _ ↔ j.1 ∈ t := Iff.of_eq (congrArg (fun a : Finset (Fin m) => j.1 ∈ a) ht)
  change f (x j.1) = y j.1 ↔ b i = true
  rw [← hfit j.1, ht']
  simp only [t, Finset.mem_filter]
  constructor
  · rintro ⟨_, hj, hbi⟩
    have hidx : index ⟨j.1,hj⟩ = i := index.apply_symm_apply i
    simpa [hidx] using hbi
  · intro hbi
    exact ⟨j.2, j.2, by
      have hidx : index j = i := index.apply_symm_apply i
      simpa only [hidx] using hbi⟩

private theorem successTrace_size {F : Set (X → Y)} {d m : ℕ}
    (h : HasGraphDim F d) (x : Fin m → X) (y : Fin m → Y) :
    (successTrace F x y).card ≤ ∑ j ∈ Finset.Iic d, m.choose j := by
  have h1 := Finset.card_le_card_shatterer (successTrace F x y)
  have h2 := Finset.card_shatterer_le_sum_vcDim (𝒜 := successTrace F x y)
  simp only [Fintype.card_fin] at h2
  refine h1.trans (h2.trans ?_)
  apply Finset.sum_le_sum_of_subset
  intro j hj
  exact Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hj).trans (trace_vcDim_le h x y))

/-- Every product graph witness satisfies the finite Sauer–Shelah counting
bound in the proof of Theorem 4.1. Its success patterns are intersections
of marginal success patterns. -/
theorem graph_product_sauer_bound {F : ∀ i, Set (A i → B i)}
    {d : Fin r → ℕ} (hd : ∀ i, HasGraphDim (F i) (d i))
    {m : ℕ} {x : Fin m → (∀ i, A i)} (h : GraphShatters (natProduct F) x) :
    2^m ≤ ∏ i, ∑ j ∈ Finset.Iic (d i), m.choose j := by
  classical
  obtain ⟨y, h⟩ := h
  let traces (i : Fin r) := successTrace (F i) (fun k => x k i) (fun k => y k i)
  let join (s : ∀ i, ↥(traces i)) : Finset (Fin m) :=
    Finset.univ.filter (fun k => ∀ i, k ∈ (s i).1)
  have hjoin : Function.Surjective join := by
    intro t
    obtain ⟨f,⟨g,hg,hf⟩,hfit⟩ := h (fun k => decide (k ∈ t))
    let s (i : Fin r) := (Finset.univ : Finset (Fin m)).filter (fun k => g i (x k i) = y k i)
    have hs (i : Fin r) : s i ∈ traces i := mem_successTrace.mpr
      ⟨g i, hg i, fun k => by simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]⟩
    refine ⟨fun i => ⟨s i, hs i⟩, ?_⟩
    ext k
    simp only [join, s, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hsuccess
      have heq : f (x k) = y k := funext fun i => (hf (x k) i).trans (hsuccess i)
      simpa only [decide_eq_true_eq] using (hfit k).mp heq
    · intro hmem i
      have heq := (hfit k).mpr (by simp [hmem])
      exact (hf (x k) i).symm.trans (congrFun heq i)
  calc
    2^m = Fintype.card (Finset (Fin m)) := by simp
    _ ≤ Fintype.card (∀ i, ↥(traces i)) := Fintype.card_le_of_surjective join hjoin
    _ = ∏ i, (traces i).card := by simp [Fintype.card_pi]
    _ ≤ _ := Finset.prod_le_prod' fun i _ => successTrace_size (hd i) _ _


/-- Each shattered product input is unique in some marginal projection. -/
theorem graph_unique_projection {m : ℕ} {F : ∀ i, Set (A i → B i)}
    {x : Fin m → (∀ i, A i)} (h : GraphShatters (natProduct F) x) (k : Fin m) :
    ∃ i, ∀ j, x j i = x k i → j = k := by
  classical
  obtain ⟨y, hall⟩ := h
  obtain ⟨f, ⟨g, _, hfg⟩, hf⟩ := hall (fun _ => true)
  obtain ⟨f', ⟨g', _, hfg'⟩, hf'⟩ := hall (fun j => decide (j ≠ k))
  have hk : f' (x k) ≠ f (x k) := by
    intro heq
    have hyes := (hf' k).mp (heq.trans ((hf k).mpr rfl))
    simp at hyes
  have hm : ∃ i, f' (x k) i ≠ f (x k) i := by
    by_contra hf
    push Not at hf
    exact hk (funext hf)
  obtain ⟨i, hi⟩ := hm
  refine ⟨i, fun j hj => ?_⟩
  by_contra hne
  have hsame : f' (x j) = f (x j) :=
    ((hf' j).mpr (by simp [hne])).trans ((hf j).mpr rfl).symm
  have hcoord := congrFun hsame i
  rw [hfg' (x j) i, hfg (x j) i, hj, ← hfg' (x k) i, ← hfg (x k) i] at hcoord
  exact hi hcoord

/-- For powers on a domain of size `d`, more than `d` shattered inputs
force repeated projections in each of the `r` factors. -/
theorem graph_power_card_bound {X : Type u} [Fintype X] {r m : ℕ}
    {F : Set (X → Y)} {x : Fin m → (Fin r → X)}
    (h : GraphShatters (natProduct (fun _ : Fin r => F)) x) :
    m ≤ max (Fintype.card X) (r * (Fintype.card X - 1)) := by
  classical
  by_cases hsmall : m ≤ Fintype.card X
  · exact hsmall.trans (le_max_left _ _)
  · have hbig : Fintype.card X < m := Nat.lt_of_not_ge hsmall
    let U (i : Fin r) := {k : Fin m // ∀ j, x j i = x k i → j = k}
    have hle (i : Fin r) : Fintype.card (U i) ≤ Fintype.card X - 1 := by
      have hni : ¬ Function.Injective (fun j : Fin m => x j i) := by
        intro hj
        have h := Fintype.card_le_of_injective _ hj
        simp only [Fintype.card_fin] at h
        omega
      unfold Function.Injective at hni
      push Not at hni
      obtain ⟨a, b, heq, hne⟩ := hni
      have out (k : U i) : x k.val i ≠ x a i := by
        intro hk
        exact hne ((k.property a hk.symm).trans (k.property b (heq.symm.trans hk.symm)).symm)
      let f (k : U i) : {v : X // v ≠ x a i} := ⟨x k.val i, out k⟩
      have hf : Function.Injective f := fun k l eq =>
        Subtype.ext (l.property k.val (congrArg Subtype.val eq))
      have hcard := Fintype.card_le_of_injective f hf
      have hcompl := Fintype.card_subtype_compl (fun v : X => v = x a i)
      have hone : Fintype.card {v : X // v = x a i} = 1 := by simp
      rw [hone] at hcompl
      exact hcard.trans (le_of_eq hcompl)
    choose i hi using graph_unique_projection h
    let f (k : Fin m) : Σ j, U j := ⟨i k, ⟨k, hi k⟩⟩
    have hf : Function.Injective f := fun _ _ eq => congrArg (fun v : Σ j, U j => v.2.val) eq
    have hcard := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin, Fintype.card_sigma] at hcard
    calc
      m ≤ ∑ j, Fintype.card (U j) := hcard
      _ ≤ ∑ _j : Fin r, (Fintype.card X - 1) := Finset.sum_le_sum (fun j _ => hle j)
      _ = r * (Fintype.card X - 1) := by simp [Nat.nsmul_eq_mul]
      _ ≤ max (Fintype.card X) (r * (Fintype.card X - 1)) := le_max_right _ _

/-- The class of all binary functions on `d` inputs has graph dimension `d`. -/
theorem graph_full_binary (d : ℕ) : HasGraphDim (Set.univ : Set (Fin d → Bool)) d := by
  refine ⟨⟨id, fun _ => true, ?_⟩, ?_⟩
  · intro b
    exact ⟨b, Set.mem_univ b, fun _ => Iff.rfl⟩
  · intro m x h
    simpa using Fintype.card_le_of_injective x h.injective

/-- The full binary class attains the exact lower endpoint of Theorem 4.1
at every positive marginal dimension and nonempty power. -/
theorem graph_full_binary_power (d r : ℕ) (hd : 0 < d) (hr : 0 < r) :
    HasGraphDim (natProduct (fun _ : Fin r => (Set.univ : Set (Fin d → Bool))))
      (max d (r * (d - 1))) := by
  have hmargin := (graph_full_binary d).1
  refine ⟨?_, fun m x h => ?_⟩
  · by_cases hle : d ≤ r * (d - 1)
    · rw [max_eq_right hle]
      let k := d - 1
      have hk : k + 1 = d := Nat.sub_add_cancel (Nat.succ_le_of_lt hd)
      obtain ⟨x, hx⟩ := (graph_full_binary (k+1)).1
      have hD := graph_power_pinned_witness hx r
      rw [hk] at hD
      exact hD
    · rw [max_eq_left (Nat.le_of_not_ge hle)]
      obtain ⟨x, hx⟩ := hmargin
      let i : Fin r := ⟨0, hr⟩
      exact graph_marginal_witness (i := i) hx (fun _ => ⟨0, hd⟩)
        (fun _ _ => false) (fun _ => Set.mem_univ _)
  · simpa using graph_power_card_bound h

end LeanPapers.DirectSums

