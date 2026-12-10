import LeanPapers.DirectSums.Risk.CayleyFrame
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

/-! A finite permutation extension from all proper color sets to one
new top color set. -/

namespace LeanPapers.DirectSums.Risk.CayleyMark

open MulOpposite

namespace Frame

variable {A : Type} [DecidableEq A] {n : ℕ}

abbrev Top (A : Type) (n : ℕ) := {S : Finset A // S.card = n+1}
abbrev Proper (S : Top A n) := {T : Level A n // T.val ⊆ S.val}

def Top.erase (S : Top A n) (s : ↥S.val) : Level A n :=
  ⟨S.val.erase s,(Finset.card_erase_of_mem s.property).trans_le (by rw [S.property]; simp)⟩

theorem Top.erase_sub (S : Top A n) (s : ↥S.val) : (S.erase s).val ⊆ S.val :=
  Finset.erase_subset _ _

abbrev MarkIndex (S : Top A n) := Σ s : ↥S.val, {T : Proper S // (s : A) ∈ T.val.val}

abbrev Coord (S : Top A n) := Proper S ⊕ MarkIndex S

variable (F : Frame A n) (S : Top A n)

/-- A regular coordinate reads one old group. A marked coordinate has
separate registers for deleted and retained colors. -/
def stepState : Coord S → Type
  | .inl T => F.Carrier T.val
  | .inr ⟨s,T⟩ => F.Carrier (S.erase s) × F.Carrier T.val.val

instance stepState_finite (c : Coord S) : Finite (F.stepState S c) := by
  cases c with
  | inl T => exact F.finite T.val
  | inr T =>
    change Finite (F.Carrier (S.erase T.1) × F.Carrier T.2.val.val)
    infer_instance

def markedInclusion (k : MarkIndex S) :
    F.Carrier (k.2.val.val.erase k.1) →* F.Carrier (S.erase k.1) :=
  F.restrict (k.2.val.val.erase k.1) (S.erase k.1)

theorem markedInclusion_injective (k : MarkIndex S) :
    Function.Injective (F.markedInclusion S k) :=
  F.restrict_injective _ _ (Finset.erase_subset_erase _ k.2.val.property)

noncomputable def markedOrigin (k : MarkIndex S) :
    (F.markedInclusion S k).range →* F.Carrier k.2.val.val :=
  (F.restrict (k.2.val.val.erase k.1) k.2.val.val).comp
    (MonoidHom.ofInjective (F.markedInclusion_injective S k)).symm.toMonoidHom

noncomputable def mark (k : MarkIndex S) : F.Carrier (S.erase k.1) → F.Carrier k.2.val.val :=
  subgroupMark (F.markedInclusion S k).range (F.markedOrigin S k) (F.gen k.2.val.val k.1)

theorem markedOrigin_apply_range (k : MarkIndex S)
    (p : F.Carrier (k.2.val.val.erase k.1)) :
    F.markedOrigin S k ⟨F.markedInclusion S k p,⟨p,rfl⟩⟩ =
      F.restrict (k.2.val.val.erase k.1) k.2.val.val p := by
  change F.restrict (k.2.val.val.erase k.1) k.2.val.val
    ((MonoidHom.ofInjective (F.markedInclusion_injective S k)).symm
      ((MonoidHom.ofInjective (F.markedInclusion_injective S k)) p)) = _
  rw [MulEquiv.symm_apply_apply]

theorem mark_square (k : MarkIndex S) (p : F.Carrier (S.erase k.1)) :
    F.mark S k p * F.mark S k p = 1 := by
  classical
  unfold mark subgroupMark
  split
  · rename_i hp
    have h := F.gen_square k.2.val.val k.1
    calc
      (F.markedOrigin S k ⟨p,hp⟩ * F.gen k.2.val.val k.1 * (F.markedOrigin S k ⟨p,hp⟩)⁻¹) *
          (F.markedOrigin S k ⟨p,hp⟩ * F.gen k.2.val.val k.1 * (F.markedOrigin S k ⟨p,hp⟩)⁻¹) =
        F.markedOrigin S k ⟨p,hp⟩ * (F.gen k.2.val.val k.1 * F.gen k.2.val.val k.1) *
          (F.markedOrigin S k ⟨p,hp⟩)⁻¹ := by group
      _ = 1 := by simp [h]
  · simp

private def regularPerm {G : Type*} [Group G] (g : G) : (Equiv.Perm G)ᵐᵒᵖ :=
  op { toFun := fun x => x*g, invFun := fun x => x*g⁻¹
       left_inv := fun _ => by simp [mul_assoc], right_inv := fun _ => by simp [mul_assoc] }

private def rightRegular (G : Type*) [Group G] : G →* (Equiv.Perm G)ᵐᵒᵖ where
  toFun := regularPerm
  map_one' := by apply MulOpposite.unop_injective; ext; simp [regularPerm]
  map_mul' a b := by apply MulOpposite.unop_injective; ext; simp [regularPerm,mul_assoc]

abbrev Permutations := ∀ i : Coord S, (Equiv.Perm (F.stepState S i))ᵐᵒᵖ

noncomputable def stepGenerator (a : A) (c : Coord S) : (Equiv.Perm (F.stepState S c))ᵐᵒᵖ := by
  cases c with
  | inl T =>
    change (Equiv.Perm (F.Carrier T.val))ᵐᵒᵖ
    exact rightRegular _ (F.gen T.val a)
  | inr k =>
    change (Equiv.Perm (F.Carrier (S.erase k.1) × F.Carrier k.2.val.val))ᵐᵒᵖ
    exact coordinateGen (k.1 : A) (F.gen (S.erase k.1)) (F.mark S k) a

theorem stepGenerator_involutive (a : A) : F.stepGenerator S a * F.stepGenerator S a = 1 := by
  funext i
  cases i with
  | inl T =>
    change rightRegular _ (F.gen T.val a) * rightRegular _ (F.gen T.val a) = 1
    rw [← map_mul,F.gen_square,map_one]
  | inr k =>
    exact coordinateGen_involutive (k.1 : A) (F.gen (S.erase k.1)) (F.mark S k)
      (F.gen_square (S.erase k.1)) (F.mark_square S k) a

/-- The finite group at one newly added top set of colors. -/
noncomputable def stepGroup : Subgroup (F.Permutations S) :=
  wordSubgroup (F.stepGenerator S) (F.stepGenerator_involutive S)

noncomputable def newGen (a : A) : F.stepGroup S :=
  wordSubgroupGenerator (F.stepGenerator S) (F.stepGenerator_involutive S) a

theorem newGen_square (a : A) : F.newGen S a * F.newGen S a = 1 :=
  Subtype.ext (F.stepGenerator_involutive S a)

theorem newGen_outside {a : A} (ha : a ∉ S.val) : F.newGen S a = 1 := by
  apply Subtype.ext
  funext i
  cases i with
  | inl T =>
    change rightRegular _ (F.gen T.val a) = 1
    rw [F.gen_outside _ (fun h => ha (T.property h)),map_one]
  | inr k =>
    apply MulOpposite.unop_injective
    apply Equiv.ext
    intro x
    obtain ⟨b,c⟩ := x
    change stepPerm (k.1 : A) (F.gen (S.erase k.1)) (F.mark S k) a (b,c) = (b,c)
    have hne : a ≠ (k.1 : A) := fun h => ha (by rw [h]; exact k.1.property)
    simp [stepPerm,hne,F.gen_outside _ (fun h => ha (S.erase_sub k.1 h))]

theorem newGen_surjective : Function.Surjective (wordValue (F.newGen S)) :=
  wordSubgroupGenerator_surjective _ _

private theorem evalWord (w : List A) (i : Coord S) :
    wordValue (F.stepGenerator S) w i = wordValue (fun a => F.stepGenerator S a i) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change F.stepGenerator S a i * wordValue (F.stepGenerator S) w i = _
    rw [ih]
    rfl

private theorem ordinary_eval (T : Proper S) (w : List A) :
    wordValue (F.stepGenerator S) w (.inl T) = rightRegular _ (wordValue (F.gen T.val) w) := by
  rw [evalWord,hom_wordValue]
  rfl

private theorem new_eval (w : List A) (i : Coord S) :
    (wordValue (F.newGen S) w).val i = wordValue (F.stepGenerator S) w i :=
  congrFun (wordValue_subgroup _ _ w) i

/-- Evaluate a regular coordinate to delete all generators outside an old subset. -/
noncomputable def stepDelete (T : Proper S) : F.stepGroup S →* F.Carrier T.val :=
  liftRelations (F.newGen S) (F.gen T.val) (F.newGen_square S) (F.gen_square T.val)
    (F.newGen_surjective S) (fun w hw => by
      have h : (wordValue (F.newGen S) w).val (.inl T) = 1 :=
        congrArg (fun g : F.stepGroup S => g.val (.inl T)) hw
      rw [new_eval,ordinary_eval] at h
      have e := congrArg (fun g : (Equiv.Perm (F.Carrier T.val))ᵐᵒᵖ => g.unop 1) h
      change 1 * wordValue (F.gen T.val) w = 1 at e
      simpa only [one_mul] using e)

theorem stepDelete_gen (T : Proper S) (a : A) :
    F.stepDelete S T (F.newGen S a) = F.gen T.val a :=
  liftRelations_gen _ _ _ _ _ _ _


private theorem wordValue_congr_on {I G : Type*} [Group G] {u v : I → G}
    (w : List I) (h : ∀ a ∈ w, u a = v a) : wordValue u w = wordValue v w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change u a * wordValue u w = v a * wordValue v w
    rw [h a List.mem_cons_self,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private theorem wordRead_congr_base (s : A) {G : Type*} [Group G] {u v : A → G} {C : Type*} [Group C]
    (mark : G → C) (w : List A) (x : G × C) (h : ∀ a ∈ w, u a = v a) :
    wordRead s u mark w x = wordRead s v mark w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change wordRead s u mark w (stepPerm s u mark a x) =
      wordRead s v mark w (stepPerm s v mark a x)
    rw [ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    have he : stepPerm s u mark a x = stepPerm s v mark a x := by
      by_cases ha : a = s
      · simp [stepPerm,ha]
      · simp [stepPerm,ha,h a List.mem_cons_self]
    rw [he]

private theorem wordRead_snd_noMark (s : A) {G C : Type*} [Group G] [Group C]
    (base : A → G) (mark : G → C) (w : List A) (x : G × C) (hs : s ∉ w) :
    (wordRead s base mark w x).2 = x.2 := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have hne : a ≠ s := fun h => hs (h ▸ List.mem_cons_self)
    have htail : s ∉ w := fun h => hs (List.mem_cons_of_mem _ h)
    change (wordRead s base mark w (stepPerm s base mark a x)).2 = _
    rw [ih _ htail]
    simp [stepPerm,hne]

private theorem restrict_comp_apply_of {R U T : Level A n}
    (h : R.val ⊆ U.val) (x : F.Carrier R) :
    F.restrict U T (F.restrict R U x) = F.restrict R T x :=
  DFunLike.congr_fun (F.restrict_comp R U T (fun _ h' => h (Finset.mem_inter.mp h').1)) x

private theorem restrict_gen_of_mem {U T : Level A n} {a : A} (h : a ∈ U.val) :
    F.restrict U T (F.gen U a) = F.gen T a := by
  by_cases ht : a ∈ T.val <;> simp [F.restrict_gen,h,ht,F.gen_outside]

private theorem restrict_erase_gen_fixed (U : Level A n) (s a : A) (h : a ≠ s) :
    F.restrict (U.erase s) U (F.restrict U (U.erase s) (F.gen U a)) = F.gen U a := by
  by_cases hm : a ∈ U.val
  · have he : a ∈ (U.erase s).val := Finset.mem_erase.mpr ⟨h,hm⟩
    rw [F.restrict_gen_of_mem hm,F.restrict_gen_of_mem he]
  · rw [F.gen_outside _ hm,map_one,map_one]

private theorem mark_agrees_old (E : Extra F) (U : Proper S) (k : MarkIndex S)
    (hs : (k.1 : A) ∈ U.val.val) (g : F.Carrier (U.val.erase k.1)) :
    F.mark S k (F.restrict (U.val.erase k.1) (S.erase k.1) g) =
      F.restrict (U.val.inter k.2.val.val) k.2.val.val
        (E.map U.val (U.val.inter k.2.val.val) k.1 Finset.inter_subset_left
          (Finset.mem_inter.mpr ⟨hs,k.2.property⟩) (F.kernelMarker U.val k.1 g)) := by
  classical
  let L := U.val.erase k.1
  let R := k.2.val.val.erase k.1
  let B := S.erase k.1
  let M := U.val.inter k.2.val.val
  have hM : L.inter R = M.erase k.1 := by
    apply Subtype.ext
    ext a
    simp only [L,R,M,Level.inter,Level.erase,Finset.mem_inter,Finset.mem_erase]
    tauto
  have hLB : L.val ⊆ B.val := Finset.erase_subset_erase _ U.property
  have hRB : R.val ⊆ B.val := Finset.erase_subset_erase _ k.2.val.property
  have hML : (M.erase k.1).val ⊆ L.val := Finset.erase_subset_erase _ Finset.inter_subset_left
  have hMR : (M.erase k.1).val ⊆ R.val := Finset.erase_subset_erase _ Finset.inter_subset_right
  by_cases he : F.restrict L B g ∈ (F.restrict R B).range
  · have hrange : F.restrict L B g ∈ (F.restrict (M.erase k.1) B).range := by
      rw [← hM]
      exact F.inclusion_range_inter L R B hLB hRB ⟨g,rfl⟩ he
    obtain ⟨p,hp⟩ := hrange
    have hg : F.restrict (M.erase k.1) L p = g := (F.restrict_injective L B hLB)
      ((F.restrict_comp_apply_of hML p).trans hp)
    have hq : F.restrict R B (F.restrict (M.erase k.1) R p) = F.restrict L B g :=
      (F.restrict_comp_apply_of hMR p).trans hp
    have hmark :
        F.mark S k (F.restrict L B g) =
          F.restrict R k.2.val.val (F.restrict (M.erase k.1) R p) * F.gen k.2.val.val k.1 *
            (F.restrict R k.2.val.val (F.restrict (M.erase k.1) R p))⁻¹ := by
      rw [← hq]
      change subgroupMark (F.markedInclusion S k).range (F.markedOrigin S k) (F.gen k.2.val.val k.1)
        (F.markedInclusion S k (F.restrict (M.erase k.1) R p)) = _
      rw [subgroupMark,dif_pos (show F.markedInclusion S k (F.restrict (M.erase k.1) R p) ∈
        (F.markedInclusion S k).range from ⟨_,rfl⟩),F.markedOrigin_apply_range]
    rw [hmark,← hg,E.onRange]
    change F.restrict R k.2.val.val (F.restrict (M.erase k.1) R p) * F.gen k.2.val.val k.1 *
      (F.restrict R k.2.val.val (F.restrict (M.erase k.1) R p))⁻¹ =
      F.restrict M k.2.val.val (F.restrict (M.erase k.1) M p * F.gen M k.1 *
        (F.restrict (M.erase k.1) M p)⁻¹)
    rw [F.restrict_comp_apply_of hMR,map_mul,map_mul,map_inv,
      F.restrict_comp_apply_of (Finset.erase_subset _ _) p,F.restrict_gen_of_mem (Finset.mem_inter.mpr ⟨hs,k.2.property⟩)]
  · have hnot : g ∉ (F.restrict (M.erase k.1) L).range := by
      rintro ⟨p,rfl⟩
      apply he
      exact ⟨F.restrict (M.erase k.1) R p,
        (F.restrict_comp_apply_of hMR p).trans (F.restrict_comp_apply_of hML p).symm⟩
    rw [E.offRange _ _ _ _ _ _ hnot,map_one]
    change subgroupMark (F.markedInclusion S k).range (F.markedOrigin S k) (F.gen k.2.val.val k.1)
      (F.restrict L B g) = 1
    exact dif_neg he


private theorem mark_eval (k : MarkIndex S) (w : List A)
    (x : F.Carrier (S.erase k.1) × F.Carrier k.2.val.val) :
    (wordValue (F.stepGenerator S) w (.inr k)).unop x =
      wordRead (k.1 : A) (F.gen (S.erase k.1)) (F.mark S k) w x := by
  rw [evalWord]
  exact coordinateGen_wordValue _ _ _ _ _

/-- Every relation in an old group continues to hold in the permutation
group when all letters of the word belong to that old subset. -/
theorem localRelation (E : Extra F) (U : Proper S) {w : List A}
    (hletters : ∀ a ∈ w, a ∈ U.val.val) (hw : wordValue (F.gen U.val) w = 1) :
    wordValue (F.stepGenerator S) w = 1 := by
  have hword (T : Level A n) : wordValue (F.gen T) w = 1 := by
    rw [← wordValue_congr_on (u := F.restrict U.val T ∘ F.gen U.val)
      (v := F.gen T) w (fun a ha => F.restrict_gen_of_mem (hletters a ha))]
    rw [← hom_wordValue,hw,map_one]
  funext c
  cases c with
  | inl T =>
    rw [ordinary_eval,hword,map_one]
    rfl
  | inr k =>
    let s : A := k.1
    let B := S.erase k.1
    let T := k.2.val.val
    have hbase : F.gen B s = 1 := F.gen_outside B (Finset.notMem_erase _ _)
    apply MulOpposite.unop_injective
    apply Equiv.ext
    intro x
    change (wordValue (F.stepGenerator S) w (.inr k)).unop x = x
    rw [mark_eval]
    by_cases hs : s ∈ U.val.val
    · let L := U.val.erase s
      let I := U.val.inter T
      let inc := F.restrict L U.val
      let del := F.restrict U.val L
      let ι := F.restrict L B
      have split : ∀ p, del (inc p) = p :=
        DFunLike.congr_fun (F.restrict_retract L U.val (Finset.erase_subset _ _))
      have hds : del (F.gen U.val s) = 1 := by
        change F.restrict U.val L (F.gen U.val s) = 1
        rw [F.restrict_gen]
        simp [L,Level.erase]
      have hsection (a : A) (ha : a ≠ s) := F.restrict_erase_gen_fixed U.val s a ha
      have hbaseCongr : ∀ a ∈ w, F.gen B a = (ι ∘ del ∘ F.gen U.val) a := by
        intro a ha
        change F.gen B a = F.restrict L B (F.restrict U.val L (F.gen U.val a))
        have hUL : U.val.val ∩ B.val ⊆ L.val := by
          intro b hb
          obtain ⟨hbU,hbB⟩ := Finset.mem_inter.mp hb
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hbB).1,hbU⟩
        rw [← MonoidHom.comp_apply, F.restrict_comp U.val L B hUL,
          F.restrict_gen_of_mem (hletters a ha)]
      rw [wordRead_congr_base _ (F.mark S k) w x hbaseCongr]
      apply wordRead_of_subgroup_relation inc del split s (F.gen U.val) ι
        (F.markedInclusion S k).range (F.markedOrigin S k) (F.gen T s) hds hsection
        ((F.restrict I T).comp (E.map U.val I s Finset.inter_subset_left
          (Finset.mem_inter.mpr ⟨hs,k.2.property⟩))) _ hw
      intro p
      have ht : correction inc del split p (F.gen U.val s) = F.kernelMarker U.val s p := by
        apply Subtype.ext
        change inc p * F.gen U.val s * (inc (p*del (F.gen U.val s)))⁻¹ =
          inc p * F.gen U.val s * (inc p)⁻¹
        rw [hds,mul_one]
      rw [ht]
      exact F.mark_agrees_old S E U k hs p
    · have hnot : s ∉ w := fun h => hs (hletters s h)
      apply Prod.ext
      · simpa only [hword B,mul_one] using wordRead_base s (F.gen B) (F.mark S k) hbase w x
      · exact wordRead_snd_noMark s (F.gen B) (F.mark S k) w x hnot

private theorem wordValue_filter {I G : Type*} [Group G] (P : I → Prop) [DecidablePred P]
    (g : I → G) (w : List I) :
    wordValue (fun a => if P a then g a else 1) w =
      wordValue g (w.filter (fun a => decide (P a))) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    unfold wordValue at ih
    by_cases ha : P a <;> simp [wordValue,ha,ih]

/-- Include an old subset into the new group by preserving its retained generators. -/
noncomputable def stepInclude (E : Extra F) (U : Proper S) : F.Carrier U.val →* F.stepGroup S := by
  let i (a : A) : F.stepGroup S := if a ∈ U.val.val then F.newGen S a else 1
  have hi (a : A) : i a * i a = 1 := by
    by_cases ha : a ∈ U.val.val <;> simp [i,ha,F.newGen_square]
  refine liftRelations (F.gen U.val) i (F.gen_square U.val) hi (F.generates U.val) ?_
  intro w hw
  rw [wordValue_filter]
  let v := w.filter (fun a => decide (a ∈ U.val.val))
  have hv : wordValue (F.gen U.val) v = 1 := by
    have hcut : (fun a => if a ∈ U.val.val then F.gen U.val a else 1) = F.gen U.val := by
      funext a
      by_cases ha : a ∈ U.val.val <;> simp [ha,F.gen_outside U.val]
    rw [← wordValue_filter (fun a => a ∈ U.val.val),hcut,hw]
  apply Subtype.ext
  exact (wordValue_subgroup _ _ v).trans (F.localRelation S E U
    (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2) hv)

theorem stepInclude_gen (E : Extra F) (U : Proper S) (a : A) :
    F.stepInclude S E U (F.gen U.val a) = if a ∈ U.val.val then F.newGen S a else 1 :=
  by
    unfold stepInclude
    apply liftRelations_gen

theorem stepDelete_include (E : Extra F) (U T : Proper S) :
    (F.stepDelete S T).comp (F.stepInclude S E U) = F.restrict U.val T.val := by
  apply F.hom_ext
  intro a
  by_cases ha : a ∈ U.val.val
  · simp [stepInclude_gen,stepDelete_gen,ha,F.restrict_gen_of_mem]
  · simp [stepInclude_gen,ha,F.restrict_gen]


def eraseProper (s : ↥S.val) : Proper S := ⟨S.erase s,S.erase_sub s⟩

private theorem stepDelete_wordValue (T : Proper S) (w : List A) :
    F.stepDelete S T (wordValue (F.newGen S) w) = wordValue (F.gen T.val) w := by
  rw [hom_wordValue]
  exact wordValue_congr_on _ (fun a _ => F.stepDelete_gen S T a)

noncomputable def stepAction (k : MarkIndex S) : F.stepGroup S →*
    (Equiv.Perm (F.Carrier (S.erase k.1) × F.Carrier k.2.val.val))ᵐᵒᵖ where
  toFun g := g.val (.inr k)
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem stepAction_wordRead (k : MarkIndex S) (w : List A)
    (x : F.Carrier (S.erase k.1) × F.Carrier k.2.val.val) :
    (F.stepAction S k (wordValue (F.newGen S) w)).unop x =
      wordRead (k.1 : A) (F.gen (S.erase k.1)) (F.mark S k) w x := by
  change ((wordValue (F.newGen S) w).val (.inr k)).unop x = _
  rw [new_eval,mark_eval]

/-- The extra map on the deletion kernel reads the mark register. -/
noncomputable def stepExtra (k : MarkIndex S) :
    (F.stepDelete S (eraseProper S k.1)).ker →* F.Carrier k.2.val.val := by
  let D := F.stepDelete S (eraseProper S k.1)
  let act := F.stepAction S k
  apply markHom (act.comp D.ker.subtype) 1
  · intro g
    obtain ⟨w,hw⟩ := F.newGen_surjective S g.val
    have hDel := MonoidHom.mem_ker.mp g.property
    change D g.val = 1 at hDel
    rw [← hw,F.stepDelete_wordValue] at hDel
    change wordValue (F.gen (S.erase k.1)) w = 1 at hDel
    change ((act g.val).unop (1,1)).1 = 1
    rw [← hw,F.stepAction_wordRead,wordRead_base _ _ _
      (F.gen_outside (S.erase k.1) (Finset.notMem_erase _ _)),hDel,mul_one]
  · intro g m
    obtain ⟨w,hw⟩ := F.newGen_surjective S g.val
    change ((act g.val).unop (1,m)).2 = m * ((act g.val).unop (1,1)).2
    rw [← hw,F.stepAction_wordRead,F.stepAction_wordRead]
    simpa only [mul_one] using congrArg Prod.snd (wordRead_markLeft (k.1 : A)
      (F.gen (S.erase k.1)) (F.mark S k) w 1 m 1)

private def baseOnly {G K : Type*} [Group G] [Group K] : G →* (Equiv.Perm (G × K))ᵐᵒᵖ where
  toFun g := op
    { toFun := fun p => (p.1*g,p.2)
      invFun := fun p => (p.1*g⁻¹,p.2)
      left_inv := fun _ => by simp [mul_assoc]
      right_inv := fun _ => by simp [mul_assoc] }
  map_one' := by
    apply MulOpposite.unop_injective
    apply Equiv.ext
    intro x
    change (x.1*1,x.2) = x
    simp
  map_mul' a b := by
    apply MulOpposite.unop_injective
    apply Equiv.ext
    intro x
    change (x.1*(a*b),x.2) = (x.1*a*b,x.2)
    rw [mul_assoc]

private theorem stepAction_include_erase (E : Extra F) (k : MarkIndex S)
    (g : F.Carrier (S.erase k.1)) (x : F.Carrier (S.erase k.1) × F.Carrier k.2.val.val) :
    (F.stepAction S k (F.stepInclude S E (eraseProper S k.1) g)).unop x = (x.1*g,x.2) := by
  have he : (F.stepAction S k).comp (F.stepInclude S E (eraseProper S k.1)) = baseOnly := by
    apply F.hom_ext
    intro a
    change F.stepAction S k
      (F.stepInclude S E (eraseProper S k.1) (F.gen (eraseProper S k.1).val a)) = _
    by_cases ha : a ∈ (eraseProper S k.1).val.val
    · have hne := (Finset.mem_erase.mp ha).1
      rw [F.stepInclude_gen,if_pos ha]
      change coordinateGen (k.1 : A) (F.gen (S.erase k.1)) (F.mark S k) a = _
      apply MulOpposite.unop_injective
      apply Equiv.ext
      intro z
      rw [show (coordinateGen (k.1 : A) (F.gen (S.erase k.1)) (F.mark S k) a).unop z =
        (z.1 * F.gen (S.erase k.1) a,z.2) by simp [coordinateGen,stepPerm,hne]]
      rfl
    · rw [F.stepInclude_gen,if_neg ha,map_one,F.gen_outside _ ha,map_one]
  exact congrArg (fun f : (Equiv.Perm (F.Carrier (S.erase k.1) × F.Carrier k.2.val.val))ᵐᵒᵖ =>
    f.unop x) (DFunLike.congr_fun he g)

/-- A conjugate of the marked color by an element of the deleted group. -/
noncomputable def stepMarker (E : Extra F) (s : ↥S.val) (g : F.Carrier (S.erase s)) :
    (F.stepDelete S (eraseProper S s)).ker :=
  let i := F.stepInclude S E (eraseProper S s)
  ⟨i g * F.newGen S s * (i g)⁻¹,MonoidHom.mem_ker.mpr (by
    have hs : F.gen (eraseProper S s).val s = 1 := F.gen_outside _ (Finset.notMem_erase _ _)
    simp [F.stepDelete_gen,hs])⟩

theorem stepExtra_marker (E : Extra F) (k : MarkIndex S)
    (g : F.Carrier (S.erase k.1)) :
    F.stepExtra S k (F.stepMarker S E k.1 g) = F.mark S k g := by
  let i := F.stepInclude S E (eraseProper S k.1)
  let f := F.stepAction S k
  change ((f (i g * F.newGen S k.1 * (i g)⁻¹)).unop (1,1)).2 = F.mark S k g
  rw [← map_inv i,map_mul,map_mul]
  change ((f (i g⁻¹)).unop ((f (F.newGen S k.1)).unop ((f (i g)).unop (1,1)))).2 = _
  rw [show (f (i g)).unop (1,1) = (g,1) by
    simpa only [one_mul] using F.stepAction_include_erase S E k g (1,1)]
  have hb : (f (F.newGen S k.1)).unop (g,1) = (g,F.mark S k g) := by
    change stepPerm (k.1 : A) (F.gen (S.erase k.1)) (F.mark S k) (k.1 : A) (g,1) = _
    simp [stepPerm]
  rw [hb]
  exact congrArg Prod.snd (F.stepAction_include_erase S E k g⁻¹ (g,F.mark S k g))

theorem stepExtra_onRange (E : Extra F) (k : MarkIndex S)
    (p : F.Carrier (k.2.val.val.erase k.1)) :
    F.stepExtra S k (F.stepMarker S E k.1 (F.restrict (k.2.val.val.erase k.1) (S.erase k.1) p)) =
      (F.kernelMarker k.2.val.val k.1 p).val := by
  classical
  rw [stepExtra_marker]
  change subgroupMark (F.markedInclusion S k).range (F.markedOrigin S k) (F.gen k.2.val.val k.1)
    (F.markedInclusion S k p) = _
  rw [subgroupMark,dif_pos (show F.markedInclusion S k p ∈ (F.markedInclusion S k).range from ⟨p,rfl⟩),
    F.markedOrigin_apply_range]
  rfl

theorem stepExtra_offRange (E : Extra F) (k : MarkIndex S)
    (g : F.Carrier (S.erase k.1)) (h : g ∉ (F.restrict (k.2.val.val.erase k.1) (S.erase k.1)).range) :
    F.stepExtra S k (F.stepMarker S E k.1 g) = 1 := by
  classical
  rw [stepExtra_marker]
  exact dif_neg h

instance coord_finite [Fintype A] : Finite (Coord S) := inferInstance

instance stepGroup_finite [Fintype A] : Finite (F.stepGroup S) := by
  classical
  letI : Fintype (Coord S) := Fintype.ofFinite _
  letI (i : Coord S) : Fintype (F.stepState S i) := Fintype.ofFinite _
  letI (i : Coord S) : Fintype (Equiv.Perm (F.stepState S i)) := Fintype.ofFinite _
  letI (i : Coord S) : Fintype (Equiv.Perm (F.stepState S i))ᵐᵒᵖ :=
    Fintype.ofEquiv _ MulOpposite.opEquiv
  exact Finite.of_injective Subtype.val (Subtype.val_injective (p := fun x : F.Permutations S => x ∈ F.stepGroup S))

end Frame

end LeanPapers.DirectSums.Risk.CayleyMark
