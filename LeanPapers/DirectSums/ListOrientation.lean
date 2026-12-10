import LeanPapers.DirectSums.DSFiberBound
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Deterministic width-bounded one-inclusion menus on arbitrary traces. -/

namespace LeanPapers.DirectSums.DS

open scoped BigOperators Classical

variable {Y : Type*} {n k d : ℕ}

private abbrev Cell (H : Set (Fin (n+1) → Y)) := ↥H × Fin (n+1)
private abbrev FiberKey (Y : Type*) (n : ℕ) := Σ _ : Fin (n+1), (Fin n → Y)
private abbrev MatchSlot (H : Set (Fin (n+1) → Y)) (k d : ℕ) :=
  (↥H × Fin d) ⊕ (FiberKey Y n × Fin k)

private def cellKey {H : Set (Fin (n+1) → Y)} (c : Cell H) : FiberKey Y n :=
  ⟨c.2,deleteCoord c.2 c.1.val⟩

private noncomputable def choices {H : Set (Fin (n+1) → Y)} (k d : ℕ)
    (c : Cell H) : Finset (MatchSlot H k d) :=
  (({c.1} : Finset ↥H) ×ˢ (Finset.univ : Finset (Fin d))).image Sum.inl ∪
    (({cellKey c} : Finset (FiberKey Y n)) ×ˢ (Finset.univ : Finset (Fin k))).image Sum.inr

private theorem card_choices_union {H : Set (Fin (n+1) → Y)} (S : Finset (Cell H)) :
    (S.biUnion (choices k d)).card =
      (S.image Prod.fst).card*d + (S.image cellKey).card*k := by
  classical
  let R := S.image Prod.fst
  let E := S.image cellKey
  let L := (R ×ˢ (Finset.univ : Finset (Fin d))).image (Sum.inl : _ → MatchSlot H k d)
  let P := (E ×ˢ (Finset.univ : Finset (Fin k))).image (Sum.inr : _ → MatchSlot H k d)
  have hset : S.biUnion (choices k d) = L ∪ P := by
    ext slot
    cases slot with
    | inl a =>
      simp only [Finset.mem_biUnion, choices, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, and_true, Sum.inl.injEq, Sum.inr_ne_inl, and_false, exists_false, or_false,
        Finset.mem_singleton, L, P, R]
      constructor
      · rintro ⟨c,hc,b,hb,he⟩
        exact ⟨a,⟨c,hc,hb.symm.trans (congrArg Prod.fst he)⟩,rfl⟩
      · rintro ⟨b,⟨c,hc,he⟩,rfl⟩
        exact ⟨c,hc,b,he.symm,rfl⟩
    | inr a =>
      simp only [Finset.mem_biUnion, choices, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, and_true, Sum.inr.injEq, Sum.inl_ne_inr, and_false, exists_false, false_or,
        Finset.mem_singleton, L, P, E]
      constructor
      · rintro ⟨c,hc,b,hb,he⟩
        exact ⟨a,⟨c,hc,hb.symm.trans (congrArg Prod.fst he)⟩,rfl⟩
      · rintro ⟨b,⟨c,hc,he⟩,rfl⟩
        exact ⟨c,hc,b,he.symm,rfl⟩
  have hdisj : Disjoint L P := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hb
    exact Sum.inr_ne_inl hy
  rw [hset,Finset.card_union_of_disjoint hdisj]
  change ((R ×ˢ Finset.univ).image Sum.inl : Finset (MatchSlot H k d)).card +
    ((E ×ˢ Finset.univ).image Sum.inr : Finset (MatchSlot H k d)).card = _
  rw [Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_fin,R,E]

private theorem count_cells_le_public_plus_excess {H : Set (Fin (n+1) → Y)}
    (S : Finset (Cell H)) (k : ℕ) :
    S.card ≤ (S.image cellKey).card*k + ∑ i, directionExcess (S.image (fun c => c.1.val)) i k := by
  classical
  let P := S.image (fun c => c.1.val)
  let E := S.image cellKey
  let U := Finset.univ.sigma (fun i : Fin (n+1) => P.image (deleteCoord i))
  have hEU : E ⊆ U := by
    intro e he
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hc)⟩
  have hfiber (e : FiberKey Y n) :
      (S.filter (fun c => cellKey c = e)).card ≤ (deletionFiber P e.1 e.2).card := by
    refine Finset.card_le_card_of_injOn (fun c => c.1.val) ?_ ?_
    · intro c hc
      obtain ⟨hc,he⟩ := Finset.mem_filter.mp hc
      have he' : deleteCoord c.2 c.1.val = e.2 :=
        congrArg (fun z : FiberKey Y n => z.2) he
      have hi : c.2 = e.1 := congrArg Sigma.fst he
      exact mem_deletionFiber.mpr ⟨Finset.mem_image_of_mem _ hc, by simpa only [hi] using he'⟩
    · intro c hc c' hc' heq
      exact Prod.ext (Subtype.ext heq)
        ((congrArg Sigma.fst (Finset.mem_filter.mp hc).2).trans
          (congrArg Sigma.fst (Finset.mem_filter.mp hc').2).symm)
  have hSplit : S.card ≤ E.card*k +
      ∑ e ∈ E, ((deletionFiber P e.1 e.2).card-k) := by
    calc
      S.card = ∑ e ∈ E, (S.filter (fun c => cellKey c = e)).card :=
        Finset.card_eq_sum_card_image _ _
      _ ≤ ∑ e ∈ E, (k + ((deletionFiber P e.1 e.2).card-k)) :=
        Finset.sum_le_sum (fun e _ => (hfiber e).trans (by omega))
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul]
  refine hSplit.trans (Nat.add_le_add_left ?_ _)
  calc
    _ ≤ ∑ e ∈ U, ((deletionFiber P e.1 e.2).card-k) := Finset.sum_le_sum_of_subset hEU
    _ = _ := by simp only [U, Finset.sum_sigma, directionExcess, P]

private theorem hall_list_cells {H : Set (Fin (n+1) → Y)} (hk : 0 < k)
    (hH : AtMost H k d) (S : Finset (Cell H)) :
    S.card ≤ (S.biUnion (choices k d)).card := by
  classical
  let P := S.image (fun c => c.1.val)
  have hPH : (P : Set (Fin (n+1)→Y)) ⊆ H := by
    intro r hr
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hr
    exact c.1.2
  have hPC : P.card = (S.image Prod.fst).card := by
    rw [show P = (S.image Prod.fst).image Subtype.val from Finset.image_image.symm,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hDensity : (∑ i, directionExcess P i k) ≤ P.card*d := by
    by_cases hp : P.Nonempty
    · exact (strict_fiber_bound P hp hk (fun m hm => hH m (hm.mono hPH))).trans
        (by rw [Nat.mul_comm d]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    · have hp' : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
      simp [hp',directionExcess]
  refine (count_cells_le_public_plus_excess S k).trans ?_
  rw [card_choices_union,← hPC,Nat.add_comm]
  exact Nat.add_le_add_right hDensity _

/-- On any trace with rank-`k` dimension at most `d`, a deterministic
width-`k` decoder makes at most `d` leave-one-out mistakes on every row.
The trace may be infinite. -/
theorem exists_listOrientation {H : Set (Fin (n+1) → Y)} (hk : 0 < k)
    (hH : AtMost H k d) :
    ∃ predict : Fin (n+1) → (Fin n → Y) → Finset Y,
      (∀ i z, (predict i z).card ≤ k) ∧
      ∀ r ∈ H, ((Finset.univ : Finset (Fin (n+1))).filter
        (fun i => r i ∉ predict i (deleteCoord i r))).card ≤ d := by
  classical
  obtain ⟨matching,hInj,hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (choices k d (H := H))).mp
      (hall_list_cells hk hH)
  let value (i : Fin (n+1)) (z : Fin n → Y) (j : Fin k) : Option Y :=
    if h : ∃ c, matching c = Sum.inr ((⟨i,z⟩ : FiberKey Y n),j)
    then some (h.choose.1.val i) else none
  let predict (i : Fin (n+1)) (z : Fin n → Y) : Finset Y :=
    Finset.univ.biUnion (fun j : Fin k => (value i z j).toFinset)
  refine ⟨predict,?_,?_⟩
  · intro i z
    have hcard (j : Fin k) : ((value i z j).toFinset).card ≤ 1 := by cases value i z j <;> simp
    exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun j _ => hcard j)).trans_eq (by simp))
  · intro r hr
    let r' : ↥H := ⟨r,hr⟩
    let bad := Finset.univ.filter (fun i => r i ∉ predict i (deleteCoord i r))
    have hPrivate (i : ↥bad) : ∃ j : Fin d, matching (r',i.val) = Sum.inl (r',j) := by
      have hhere := Finset.mem_union.mp (hmem (r',i.val))
      rcases hhere with hl | hR
      · obtain ⟨⟨s,j⟩, hs, he⟩ := Finset.mem_image.mp hl
        have hr' := Finset.mem_singleton.mp (Finset.mem_product.mp hs).1
        change s = r' at hr'
        exact ⟨j,by rw [← he,hr']⟩
      · obtain ⟨⟨s,j⟩, hs, he⟩ := Finset.mem_image.mp hR
        have hkey := Finset.mem_singleton.mp (Finset.mem_product.mp hs).1
        change s = cellKey (r',i.val) at hkey
        subst s
        have hval : ∃ c, matching c = Sum.inr ((⟨i.val,deleteCoord i.val r⟩ : FiberKey Y n),j) :=
          ⟨(r',i.val),he.symm⟩
        have hchoose := hInj (hval.choose_spec.trans he)
        exfalso
        apply (Finset.mem_filter.mp i.property).2
        refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,?_⟩
        have hv : value i.val (deleteCoord i.val r) j = some (r i.val) := by
          simp only [value,dif_pos hval]
          exact congrArg (fun c : Cell H => some (c.1.val i.val)) hchoose
        simp [hv]
    let f (i : ↥bad) : Fin d := (hPrivate i).choose
    have hinj : Function.Injective f := by
      intro i j he
      have hf : matching (r',i.val) = Sum.inl (r',f i) := (hPrivate i).choose_spec
      have hg : matching (r',j.val) = Sum.inl (r',f j) := (hPrivate j).choose_spec
      apply Subtype.ext
      have hm : matching (r',i.val) = matching (r',j.val) := by rw [hf,hg,he]
      exact congrArg Prod.snd (hInj hm)
    have h := Fintype.card_le_of_injective f hinj
    simpa only [Fintype.card_coe,Fintype.card_fin] using h

end LeanPapers.DirectSums.DS
