import LeanPapers.DirectSums.PACSpectrum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Powerset

/-! Finite-alphabet pseudocubes contain arbitrarily large Cartesian patterns. -/

namespace LeanPapers.DirectSums

open scoped BigOperators

theorem DS.Cube.pow_le_card {Y : Type} {n k : ℕ} {W : Finset (Fin n → Y)}
    (h : DS.Cube k W) : (k+1)^n ≤ W.card := by
  classical
  induction n with
  | zero => simpa using Finset.card_pos.mpr h.nonempty
  | succ n ih =>
    letI : DecidableEq (Fin n → Y) := Classical.decEq _
    let project (r : Fin (n+1) → Y) (i : Fin n) := r i.succ
    let W' := W.image project
    have hSmall := ih (W := W') (h.project ⟨Fin.succ,Fin.succ_injective _⟩)
    have hFiber (v : Fin n → Y) (hv : v ∈ W') :
        k+1 ≤ (W.filter (fun r => project r = v)).card := by
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨e,hinj,he⟩ := h.fiber r hr 0
      let into (i : Fin (k+1)) : ↑(W.filter (fun u => project u = project r)) :=
        ⟨e i,Finset.mem_filter.mpr ⟨(he i).1,
          funext (fun j => (he i).2 j.succ (Fin.succ_ne_zero _))⟩⟩
      have hi : Function.Injective into := fun i j heq => hinj (congrArg Subtype.val heq)
      simpa using Fintype.card_le_of_injective into hi
    calc
      (k+1)^(n+1) = (k+1)^n*(k+1) := pow_succ _ _
      _ ≤ W'.card*(k+1) := Nat.mul_le_mul_right _ hSmall
      _ = ∑ _v ∈ W', (k+1) := by rw [Finset.sum_const,smul_eq_mul]
      _ ≤ ∑ v ∈ W', (W.filter (fun r => project r = v)).card := Finset.sum_le_sum hFiber
      _ = W.card := (Finset.card_eq_sum_card_image project W).symm

namespace Lists

private def TraceCartesian {Y : Type} {m : ℕ} (W : Finset (Fin m → Y)) (p t : ℕ) : Prop :=
  ∃ x : Fin t ↪ Fin m, ∃ label : Fin t → (Fin p ↪ Y),
    ∀ word : Fin t → Fin p, ∃ r ∈ W, ∀ i, r (x i) = label i (word i)

private def forgetFirst {Y : Type} {m : ℕ} (f : Fin (m+1) → Y) : Fin m → Y :=
  fun j => f j.succ

private noncomputable def prefixes {Y : Type} {m : ℕ} (W : Finset (Fin (m+1) → Y)) :
    Finset (Fin m → Y) := by
  classical
  exact W.image (@forgetFirst Y m)

private noncomputable def commonSlice {Y : Type} {m : ℕ} (W : Finset (Fin (m+1) → Y))
    (labels : Finset Y) : Finset (Fin m → Y) := by
  classical
  exact (prefixes W).filter (fun r => ∀ label ∈ labels, Fin.cons label r ∈ W)

private theorem mem_commonSlice {Y : Type} {m : ℕ} {W : Finset (Fin (m+1) → Y)}
    {L : Finset Y} {r : Fin m → Y} :
    r ∈ commonSlice W L ↔ r ∈ prefixes W ∧ ∀ y ∈ L, Fin.cons y r ∈ W := by
  classical
  unfold commonSlice
  exact Finset.mem_filter

private theorem traceCartesian_of_prefixes {Y : Type} {m p t : ℕ}
    {W : Finset (Fin (m+1) → Y)} (h : TraceCartesian (prefixes W) p t) :
    TraceCartesian W p t := by
  classical
  obtain ⟨x,L,hfit⟩ := h
  refine ⟨x.trans ⟨Fin.succ,Fin.succ_injective _⟩,L,fun w => ?_⟩
  obtain ⟨f,hf,hF⟩ := hfit w
  unfold prefixes at hf
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
  exact ⟨g,hg,hF⟩

private theorem traceCartesian_of_slice {Y : Type} {m p t : ℕ}
    {W : Finset (Fin (m+1) → Y)} (L : Finset Y) (hL : L.card = p)
    (h : TraceCartesian (commonSlice W L) p t) : TraceCartesian W p (t+1) := by
  classical
  obtain ⟨x,labels,hfit⟩ := h
  let lEquiv : ↥L ≃ Fin p := Fintype.equivFinOfCardEq (by simpa using hL)
  let first : Fin p ↪ Y := lEquiv.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hFirst (j : Fin p) : first j ∈ L := (lEquiv.symm j).property
  let big : Fin (t+1) → Fin (m+1) := Fin.cons 0 (fun i => (x i).succ)
  have hbig : Function.Injective big := by
    intro i j hij
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro _; rfl
    · intro h
      exact False.elim (Fin.succ_ne_zero _ (by simpa only [big,Fin.cons_zero,Fin.cons_succ] using h.symm))
    · intro h
      exact False.elim (Fin.succ_ne_zero _ (by simpa only [big,Fin.cons_zero,Fin.cons_succ] using h))
    · intro h
      exact congrArg Fin.succ (x.injective (Fin.succ_injective _
        (by simpa only [big,Fin.cons_succ] using h)))
  refine ⟨⟨big,hbig⟩,Fin.cons first labels,fun word => ?_⟩
  obtain ⟨f,hf,hF⟩ := hfit (fun i => word i.succ)
  have hmem := (mem_commonSlice.mp hf).2 _ (hFirst (word 0))
  refine ⟨Fin.cons (first (word 0)) f,hmem,fun i => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact hF j

private noncomputable def fiberAt {Y : Type} {m : ℕ} (W : Finset (Fin (m+1) → Y))
    (r : Fin m → Y) : Finset (Fin (m+1) → Y) := by
  classical
  exact W.filter (fun u => forgetFirst u = r)

private theorem fiber_label_injective {Y : Type} {m : ℕ} (W : Finset (Fin (m+1) → Y))
    (r : Fin m → Y) :
    Set.InjOn (fun u : Fin (m+1) → Y => u 0) (fiberAt W r : Set (Fin (m+1) → Y)) := by
  classical
  intro a ha b hb h
  change a ∈ fiberAt W r at ha
  change b ∈ fiberAt W r at hb
  unfold fiberAt at ha hb
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  funext j
  refine Fin.cases h (fun i => congrFun (ha'.trans hb'.symm) i) j

private theorem slice_cover_large_fibers {Y : Type} [Fintype Y] {m p : ℕ}
    (W : Finset (Fin (m+1) → Y)) (r : Fin m → Y) (hr : r ∈ prefixes W)
    (hbig : p ≤ (fiberAt W r).card) :
    ∃ L : {L : Finset Y // L.card = p}, r ∈ commonSlice W L.val := by
  classical
  let avail := (fiberAt W r).image (fun u => u 0)
  have he : avail.card = (fiberAt W r).card := Finset.card_image_iff.mpr (fiber_label_injective _ _)
  obtain ⟨L,hL,hcard⟩ := Finset.exists_subset_card_eq (he.symm ▸ hbig : p ≤ avail.card)
  refine ⟨⟨L,hcard⟩,mem_commonSlice.mpr ⟨hr,fun y hy => ?_⟩⟩
  obtain ⟨f,hf,hfy⟩ := Finset.mem_image.mp (hL hy)
  unfold fiberAt at hf
  have hf' := Finset.mem_filter.mp hf
  have hfcons : Fin.cons y r = f := by
    funext j
    exact Fin.cases hfy.symm (fun i => (congrFun hf'.2 i).symm) j
  rw [hfcons]
  exact hf'.1

private theorem recurrence_count {Y : Type} [Fintype Y] {m p : ℕ}
    (W : Finset (Fin (m+1) → Y)) :
    W.card ≤ (p-1)*(prefixes W).card + Fintype.card Y *
      ∑ L : {L : Finset Y // L.card = p}, (commonSlice W L.val).card := by
  classical
  let Ls := {L : Finset Y // L.card = p}
  let P := prefixes W
  let rich := P.filter (fun r => p ≤ (fiberAt W r).card)
  have included : rich ⊆ Finset.univ.biUnion (fun L : Ls => commonSlice W L.val) := by
    intro r hr
    obtain ⟨hP,hbig⟩ := Finset.mem_filter.mp hr
    obtain ⟨L,hL⟩ := slice_cover_large_fibers W r hP hbig
    exact Finset.mem_biUnion.mpr ⟨L,Finset.mem_univ _,hL⟩
  have countRich : rich.card ≤ ∑ L : Ls, (commonSlice W L.val).card :=
    (Finset.card_le_card included).trans Finset.card_biUnion_le
  have fiberBound (r : Fin m → Y) :
      (fiberAt W r).card ≤ (p-1) + (if p ≤ (fiberAt W r).card then Fintype.card Y else 0) := by
    split
    · have hCard : (fiberAt W r).card ≤ (Finset.univ : Finset Y).card :=
        Finset.card_le_card_of_injOn (fun u => u 0) (fun _ _ => Finset.mem_univ _) (fiber_label_injective _ _)
      rw [Finset.card_univ] at hCard
      omega
    · omega
  calc
    W.card = ∑ r ∈ P, (fiberAt W r).card := by
      unfold P prefixes fiberAt
      exact Finset.card_eq_sum_card_image forgetFirst W
    _ ≤ ∑ r ∈ P, ((p-1) + (if p ≤ (fiberAt W r).card then Fintype.card Y else 0)) :=
      Finset.sum_le_sum (fun r _ => fiberBound r)
    _ = (p-1)*P.card + Fintype.card Y * rich.card := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      simp only [rich,Finset.sum_const,smul_eq_mul]
      ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ countRich) _

private theorem traceCartesian_zero {Y : Type} {m p : ℕ} {W : Finset (Fin m → Y)}
    (h : W.Nonempty) : TraceCartesian W p 0 := by
  obtain ⟨r,hr⟩ := h
  exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩,Fin.elim0,fun _ => ⟨r,hr,fun i => i.elim0⟩⟩

private theorem trace_bound {Y : Type} [Fintype Y] {p : ℕ} (hp : 2 ≤ p) :
    ∀ {m t : ℕ} (W : Finset (Fin m → Y)), ¬TraceCartesian W p (t+1) →
      W.card ≤ (p-1)^m * ((Fintype.card Y * Fintype.card {L : Finset Y // L.card = p} + 1)*(m+1))^t := by
  classical
  let B := Fintype.card Y * Fintype.card {L : Finset Y // L.card = p} + 1
  intro m
  induction m with
  | zero =>
    intro t W _
    have h : W.card ≤ Fintype.card (Fin 0 → Y) := Finset.card_le_univ _
    have hs : W.card ≤ 1 := by simpa using h
    exact hs.trans (by
      change 1 ≤ (p-1)^0 * (B*(0+1))^t
      simp only [pow_zero,zero_add,mul_one,one_mul]
      exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by dsimp [B]; omega)))
  | succ m ih =>
    intro t W hNo
    have hP := ih (t := t) (prefixes W) (fun h => hNo (traceCartesian_of_prefixes h))
    have hRec := recurrence_count (p := p) W
    cases t with
    | zero =>
      have he (L : {L : Finset Y // L.card = p}) : commonSlice W L.val = ∅ := by
        by_contra h
        exact hNo (traceCartesian_of_slice _ L.property
          (traceCartesian_zero (Finset.nonempty_iff_ne_empty.mpr h)))
      simp only [he,Finset.card_empty,Finset.sum_const_zero,mul_zero,add_zero] at hRec
      simp only [pow_zero,mul_one] at hP ⊢
      rw [pow_succ,mul_comm]
      exact hRec.trans (Nat.mul_le_mul_left _ hP)
    | succ t =>
      have hSlice (L : {L : Finset Y // L.card = p}) :
          (commonSlice W L.val).card ≤ (p-1)^m*(B*(m+1))^t :=
        ih _ (fun h => hNo (traceCartesian_of_slice _ L.property h))
      have hSum : (∑ L : {L : Finset Y // L.card = p}, (commonSlice W L.val).card) ≤
          Fintype.card {L : Finset Y // L.card = p} * ((p-1)^m*(B*(m+1))^t) :=
        (Finset.sum_le_sum (fun L _ => hSlice L)).trans_eq (by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul])
      let s := B*(m+1)
      have hL := Nat.add_le_add (Nat.mul_le_mul_left (p-1) hP)
        (Nat.mul_le_mul_left (Fintype.card Y) hSum)
      have hStep : s^(t+1)+B*s^t ≤ (B*(m+1+1))^(t+1) := by
        have he : B*(m+1+1) = s+B := by dsimp [s]; ring
        rw [he,pow_succ (s+B) t]
        calc
          _ = s^t*(s+B) := by rw [pow_succ]; ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right s B) t)
      refine hRec.trans (hL.trans ?_)
      change (p-1)*((p-1)^m*s^(t+1)) + Fintype.card Y *
        (Fintype.card {L : Finset Y // L.card = p} * ((p-1)^m*s^t)) ≤
        (p-1)^(m+1)*(B*(m+1+1))^(t+1)
      calc
        _ ≤ (p-1)*((p-1)^m*s^(t+1)) + (p-1)*((p-1)^m*(B*s^t)) := by
          apply Nat.add_le_add_left
          have hB : Fintype.card Y * Fintype.card {L : Finset Y // L.card = p} ≤ (p-1)*B :=
            (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))
          have hh := Nat.mul_le_mul_right ((p-1)^m*s^t) hB
          exact (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh)
        _ = (p-1)^(m+1)*(s^(t+1)+B*s^t) := by rw [pow_succ]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ hStep


/-- In a finite alphabet, arbitrarily large rank-`p-1` pseudocubes
force arbitrarily large Cartesian patterns with `p` labels per input. -/
theorem cartesianShatters_of_unbounded_finite_alphabet_cubes
    {X Y : Type} [Fintype Y] {F : PartialClass X Y} {p : ℕ} (hp : 2 ≤ p)
    (hC : ∀ m, HasDefinedCube F (p-1) m) (t : ℕ) : CartesianShatters F p t := by
  classical
  cases t with
  | zero =>
    obtain ⟨_,W,hW,hrep⟩ := hC 0
    obtain ⟨row,hr⟩ := hW.nonempty
    obtain ⟨f,hf,_⟩ := hrep row hr
    exact ⟨⟨Fin.elim0,fun i => i.elim0⟩,Fin.elim0,fun _ => ⟨f,hf,fun i => i.elim0⟩⟩
  | succ t =>
    by_contra hNo
    let B := Fintype.card Y * Fintype.card {L : Finset Y // L.card = p} + 1
    apply no_polynomial_ratio (a := p) (k := p-1) (c := B^t) (d := t) (by omega)
    intro m
    obtain ⟨x,W,hW,hrep⟩ := hC m
    have hN : ¬TraceCartesian W p (t+1) := by
      rintro ⟨e,L,hL⟩
      apply hNo
      refine ⟨e.trans x,L,fun word => ?_⟩
      obtain ⟨row,hr,hRow⟩ := hL word
      obtain ⟨f,hf,hFit⟩ := hrep row hr
      exact ⟨f,hf,fun i => (hFit (e i)).trans (congrArg some (hRow i))⟩
    have hpow : p^m ≤ W.card := by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using hW.pow_le_card
    apply hpow.trans ((trace_bound hp W hN).trans_eq ?_)
    change (p-1)^m * (B*(m+1))^t = B^t * (m+1)^t * (p-1)^m
    rw [mul_pow,mul_comm]

theorem ExactPACListWidth.cartesianShatters {X Y : Type} [Fintype Y] {F : PartialClass X Y}
    {p : ℕ} (h : ExactPACListWidth F p) (hp : 2 ≤ p) :
    ∀ t, CartesianShatters F p t := by
  have hnot : ¬PACListLearnable F (p-1) := h.2.2 _ (by omega) (by omega)
  have hInf : ¬∃ d, DefinedAtMost F (p-1) d :=
    fun h => hnot ((pacListLearnable_iff_definedAtMost (by omega)).mpr h)
  exact cartesianShatters_of_unbounded_finite_alphabet_cubes hp
    (unbounded_definedCubes_of_not_finite hInf)


/-- Finite labels and width-one PAC learning bound the number of
fully defined traces on any fixed inputs by a uniform polynomial. -/
theorem PACListLearnable.finiteTraceGrowth {X Y : Type} [Fintype Y] {F : PartialClass X Y}
    (hF : PACListLearnable F 1) :
    ∃ c d : ℕ, ∀ (n : ℕ) (x : Fin n ↪ X) (W : Finset (Fin n → Y)),
      (∀ u ∈ W, ∃ f ∈ F, ∀ i, f (x i) = some (u i)) → W.card ≤ c*(n+1)^d := by
  obtain ⟨d,hd⟩ := (pacListLearnable_iff_definedAtMost Nat.one_pos).mp hF
  let B := Fintype.card Y * Fintype.card {L : Finset Y // L.card = 2} + 1
  refine ⟨B^d,d,fun n x W hrep => ?_⟩
  have hNo : ¬TraceCartesian W 2 (d+1) := by
    rintro ⟨e,L,hFit⟩
    have hSh : CartesianShatters F 2 (d+1) := by
      refine ⟨e.trans x,L,fun word => ?_⟩
      obtain ⟨r,hr,hR⟩ := hFit word
      obtain ⟨f,hf,hF⟩ := hrep r hr
      exact ⟨f,hf,fun i => (hF (e i)).trans (congrArg some (hR i))⟩
    have hd := hd _ (hSh.hasDefinedCube (by decide : 1 < 2))
    omega
  have h := trace_bound (p := 2) (by decide) W hNo
  have h' : W.card ≤ (B*(n+1))^d := by simpa [B] using h
  exact h'.trans_eq (mul_pow _ _ _)


/-- Binary traces on a restriction with no large Cartesian patterns are
uniformly polynomial in the number of restricted inputs. -/
theorem binary_trace_bound {X : Type} {F : PartialClass X Bool}
    {n d : ℕ} {x : Fin n ↪ X} {W : Finset (Fin n → Bool)}
    (hNo : ¬CartesianShatters F 2 (d+1))
    (hrep : ∀ r ∈ W, ∃ f ∈ F, ∀ i, f (x i) = some (r i)) :
    W.card ≤ 3^d*(n+1)^d := by
  classical
  have hN : ¬TraceCartesian W 2 (d+1) := by
    rintro ⟨e,L,hFit⟩
    apply hNo
    refine ⟨e.trans x,L,fun word => ?_⟩
    obtain ⟨r,hr,hR⟩ := hFit word
    obtain ⟨f,hf,hF⟩ := hrep r hr
    exact ⟨f,hf,fun i => (hF (e i)).trans (congrArg some (hR i))⟩
  have hb := trace_bound (p := 2) (by decide) W hN
  have hCard : Fintype.card {L : Finset Bool // L.card = 2} = 1 := by decide
  simp only [Nat.reduceSubDiff,one_pow,one_mul,Fintype.card_bool,hCard,Nat.reduceMul,Nat.reduceAdd,
    mul_pow] at hb
  exact hb

end Lists
end LeanPapers.DirectSums
