import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group

/-! One finite permutation coordinate for the recursive group construction.
A distinguished generator is recorded in a second register exactly when
the first register lies in the specified retained coset. -/

namespace LeanPapers.DirectSums.Risk.CayleyMark

variable {A G K B C : Type*} [DecidableEq A] [Group G] [Group K] [Group B] [Group C]

/-- Word evaluation in the same order as right multiplication on a register. -/
def wordValue (gen : A → G) (w : List A) : G := (w.map gen).prod

/-- Read a letter in the first register, or record its mark in the second. -/
def stepPerm (s : A) (base : A → B) (mark : B → C) (a : A) : Equiv.Perm (B × C) :=
  if a = s then
    { toFun := fun x => (x.1,x.2 * mark x.1)
      invFun := fun x => (x.1,x.2 * (mark x.1)⁻¹)
      left_inv := fun _ => by simp [mul_assoc]
      right_inv := fun _ => by simp [mul_assoc] }
  else
    { toFun := fun x => (x.1 * base a,x.2)
      invFun := fun x => (x.1 * (base a)⁻¹,x.2)
      left_inv := fun _ => by simp [mul_assoc]
      right_inv := fun _ => by simp [mul_assoc] }

/-- Full action of a word on the two registers. -/
def wordRead (s : A) (base : A → B) (mark : B → C) (w : List A) (x : B × C) : B × C :=
  w.foldl (fun y a => stepPerm s base mark a y) x

variable (inc : K →* G) (del : G →* K) (split : ∀ p, del (inc p) = p)

/-- The kernel adjustment after reading a new group element from a fixed section. -/
def correction (p : K) (y : G) : del.ker :=
  ⟨inc p * y * (inc (p * del y))⁻¹, MonoidHom.mem_ker.mpr (by simp [split])⟩

theorem correction_one (p : K) : correction inc del split p 1 = 1 := by
  apply Subtype.ext
  simp [correction]

theorem correction_section (p : K) (y : G) (hy : inc (del y) = y) :
    correction inc del split p y = 1 := by
  apply Subtype.ext
  change inc p * y * (inc (p * del y))⁻¹ = 1
  rw [map_mul, hy, mul_inv_cancel]

theorem correction_mul (p : K) (y z : G) :
    correction inc del split p (y*z) =
      correction inc del split p y * correction inc del split (p*del y) z := by
  apply Subtype.ext
  change inc p * (y*z) * (inc (p*del (y*z)))⁻¹ =
    inc p * y * (inc (p*del y))⁻¹ * (inc (p*del y) * z * (inc (p*del y*del z))⁻¹)
  rw [map_mul del, ← mul_assoc p (del y)]
  group

variable (s : A) (gen : A → G) (ι : K →* B) (mark : B → C)

/-- When the starting coset misses the retained base set, all marks vanish. -/
theorem wordRead_vacant (hs : del (gen s) = 1) (o : B)
    (vacant : ∀ p : K, mark (o * ι p) = 1) (w : List A) (p : K) (h : C) :
    wordRead s (ι ∘ del ∘ gen) mark w (o * ι p,h) =
      (o * ι (p * del (wordValue gen w)),h) := by
  induction w generalizing p h with
  | nil => simp [wordRead,wordValue]
  | cons a w ih =>
    have hstep : stepPerm s (ι ∘ del ∘ gen) mark a (o * ι p,h) =
        (o * ι (p * del (gen a)),h) := by
      by_cases ha : a = s
      · subst a
        simp [stepPerm, vacant, hs]
      · simp [stepPerm,ha,Function.comp_apply,mul_assoc]
    simp only [wordRead,List.foldl_cons]
    rw [hstep]
    simpa only [wordRead,wordValue,List.map_cons,List.prod_cons,map_mul,mul_assoc] using
      ih (p * del (gen a)) h

/-- In a coset meeting the retained base set, the second register reads the
extra retraction of the kernel part of the word. -/
theorem wordRead_retained (hs : del (gen s) = 1)
    (hsection : ∀ a ≠ s, inc (del (gen a)) = gen a)
    (o : B) (c : C) (extra : del.ker →* C)
    (agree : ∀ p : K, mark (o * ι p) = c * extra (correction inc del split p (gen s)) * c⁻¹)
    (w : List A) (p : K) (h : C) :
    wordRead s (ι ∘ del ∘ gen) mark w (o * ι p,h) =
      (o * ι (p * del (wordValue gen w)),
        h * (c * extra (correction inc del split p (wordValue gen w)) * c⁻¹)) := by
  induction w generalizing p h with
  | nil => simp [wordRead,wordValue,correction_one]
  | cons a w ih =>
    have hstep : stepPerm s (ι ∘ del ∘ gen) mark a (o * ι p,h) =
        (o * ι (p * del (gen a)),h * (c * extra (correction inc del split p (gen a)) * c⁻¹)) := by
      by_cases ha : a = s
      · subst a
        simp [stepPerm, agree, hs]
      · simp [stepPerm,ha,correction_section inc del split p (gen a) (hsection a ha),
          Function.comp_apply,mul_assoc]
    simp only [wordRead,List.foldl_cons]
    rw [hstep]
    change wordRead s (ι ∘ del ∘ gen) mark w _ = _
    rw [ih]
    simp only [wordValue,List.map_cons,List.prod_cons,map_mul,correction_mul]
    apply Prod.ext <;> group

/-- All word relations of a local group hold in the two-register action. A
retained coset may be shifted to any origin within the subgroup of allowed marks. -/
theorem wordRead_of_relation (hs : del (gen s) = 1)
    (hsection : ∀ a ≠ s, inc (del (gen a)) = gen a)
    (extra : del.ker →* C)
    (regions : ∀ g : B, (∀ p : K, mark (g * ι p) = 1) ∨
      ∃ (o : B) (p : K) (c : C), g = o * ι p ∧
        ∀ k : K, mark (o * ι k) = c * extra (correction inc del split k (gen s)) * c⁻¹)
    {w : List A} (hw : wordValue gen w = 1) (x : B × C) :
    wordRead s (ι ∘ del ∘ gen) mark w x = x := by
  obtain ⟨g,h⟩ := x
  rcases regions g with vacant | ⟨o,p,c,rfl,agree⟩
  · simpa [hw] using wordRead_vacant del s gen ι mark hs g vacant w 1 h
  · rw [wordRead_retained inc del split s gen ι mark hs hsection o c extra agree w p h]
    simp [hw,correction_one]


/-- Mark an allowed base element by a conjugate of the distinguished target generator. -/
noncomputable def subgroupMark (U : Subgroup B) (f : U →* C) (t : C) (b : B) : C := by
  classical
  exact if hb : b ∈ U then f ⟨b,hb⟩ * t * (f ⟨b,hb⟩)⁻¹ else 1

theorem subgroupMark_translate (U : Subgroup B) (f : U →* C) (t : C) (b : U) (k : B) :
    subgroupMark U f t ((b : B) * k) = f b * subgroupMark U f t k * (f b)⁻¹ := by
  classical
  by_cases hk : k ∈ U
  · have hbk : (b : B) * k ∈ U := U.mul_mem b.property hk
    have he : (⟨(b : B)*k,hbk⟩ : U) = b * ⟨k,hk⟩ := rfl
    simp only [subgroupMark,dif_pos hk,dif_pos hbk,he,map_mul]
    group
  · have hb : (b : B) * k ∉ U := by
      intro h
      apply hk
      simpa [← mul_assoc] using U.mul_mem (U.inv_mem b.property) h
    simp [subgroupMark,hk,hb]

/-- For a subgroup marker the local relation only needs to be checked on
the coset through the identity; equivariance supplies all other cosets. -/
theorem wordRead_of_subgroup_relation
    (U : Subgroup B) (f : U →* C) (t : C)
    (hs : del (gen s) = 1) (hsection : ∀ a ≠ s, inc (del (gen a)) = gen a)
    (extra : del.ker →* C)
    (agree : ∀ p : K, subgroupMark U f t (ι p) = extra (correction inc del split p (gen s)))
    {w : List A} (hw : wordValue gen w = 1) (x : B × C) :
    wordRead s (ι ∘ del ∘ gen) (subgroupMark U f t) w x = x := by
  classical
  apply wordRead_of_relation inc del split s gen ι _ hs hsection extra _ hw x
  intro g
  by_cases h : ∃ p : K, g * ι p ∈ U
  · obtain ⟨p,hp⟩ := h
    let b : U := ⟨g * ι p,hp⟩
    refine Or.inr ⟨b,p⁻¹,f b,?_,?_⟩
    · simp [b,mul_assoc]
    · intro k
      rw [subgroupMark_translate,agree]
  · exact Or.inl (fun p => by simp [subgroupMark,show g * ι p ∉ U from fun hp => h ⟨p,hp⟩])

omit [DecidableEq A] in
theorem wordValue_append (gen : A → G) (u v : List A) :
    wordValue gen (u ++ v) = wordValue gen u * wordValue gen v := by
  simp [wordValue,List.prod_append]

omit [DecidableEq A] in
theorem wordValue_reverse (gen : A → G) (sq : ∀ a, gen a * gen a = 1) (w : List A) :
    wordValue gen w.reverse = (wordValue gen w)⁻¹ := by
  induction w with
  | nil => simp [wordValue]
  | cons a w ih =>
    have ha : gen a = (gen a)⁻¹ := eq_inv_of_mul_eq_one_right (sq a)
    rw [List.reverse_cons,wordValue_append,ih]
    change (wordValue gen w)⁻¹ * (gen a * 1) = (gen a * wordValue gen w)⁻¹
    rw [mul_one,mul_inv_rev,← ha]

/-- The subgroup of positive words is closed under inverses when every
generator is an involution. -/
def wordSubgroup (gen : A → G) (sq : ∀ a, gen a * gen a = 1) : Subgroup G where
  carrier := Set.range (wordValue gen)
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u++v,wordValue_append gen u v⟩
  inv_mem' := by
    rintro _ ⟨w,rfl⟩
    exact ⟨w.reverse,wordValue_reverse gen sq w⟩

def wordSubgroupGenerator (gen : A → G) (sq : ∀ a, gen a * gen a = 1) (a : A) :
    wordSubgroup gen sq := ⟨gen a,⟨[a],by simp [wordValue]⟩⟩

omit [DecidableEq A] in
theorem wordValue_subgroup (gen : A → G) (sq : ∀ a, gen a * gen a = 1) (w : List A) :
    (wordValue (wordSubgroupGenerator gen sq) w).val = wordValue gen w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [wordValue,List.map_cons,List.prod_cons] at ih ⊢
    change gen a * ((List.map (wordSubgroupGenerator gen sq) w).prod).val =
      gen a * (List.map gen w).prod
    rw [ih]

omit [DecidableEq A] in
theorem wordSubgroupGenerator_surjective (gen : A → G) (sq : ∀ a, gen a * gen a = 1) :
    Function.Surjective (wordValue (wordSubgroupGenerator gen sq)) := by
  rintro ⟨g,⟨w,rfl⟩⟩
  exact ⟨w,Subtype.ext (wordValue_subgroup gen sq w)⟩

/-- Word relations suffice to descend to a homomorphism between generated groups. -/
noncomputable def liftRelations (gen : A → G) (out : A → C)
    (genSq : ∀ a, gen a * gen a = 1) (outSq : ∀ a, out a * out a = 1)
    (surj : Function.Surjective (wordValue gen))
    (rels : ∀ w, wordValue gen w = 1 → wordValue out w = 1) : G →* C := by
  classical
  have descend (u v : List A) (h : wordValue gen u = wordValue gen v) :
      wordValue out u = wordValue out v := by
    have he := rels (u ++ v.reverse) (by rw [wordValue_append,wordValue_reverse _ genSq,h,mul_inv_cancel])
    rw [wordValue_append,wordValue_reverse _ outSq] at he
    exact eq_of_mul_inv_eq_one he
  let F (g : G) := wordValue out (Classical.choose (surj g))
  have onWord (w : List A) : F (wordValue gen w) = wordValue out w :=
    descend _ w (Classical.choose_spec (surj _))
  refine { toFun := F, map_one' := onWord [], map_mul' := ?_ }
  rintro g h
  obtain ⟨u,rfl⟩ := surj g
  obtain ⟨v,rfl⟩ := surj h
  rw [← wordValue_append,onWord,wordValue_append,onWord,onWord]

omit [DecidableEq A] in
theorem liftRelations_word (gen : A → G) (out : A → C)
    (genSq : ∀ a, gen a * gen a = 1) (outSq : ∀ a, out a * out a = 1)
    (surj : Function.Surjective (wordValue gen))
    (rels : ∀ w, wordValue gen w = 1 → wordValue out w = 1) (w : List A) :
    liftRelations gen out genSq outSq surj rels (wordValue gen w) = wordValue out w := by
  let u := Classical.choose (surj (wordValue gen w))
  have h := Classical.choose_spec (surj (wordValue gen w))
  have he := rels (u ++ w.reverse) (by rw [wordValue_append,wordValue_reverse _ genSq,h,mul_inv_cancel])
  rw [wordValue_append,wordValue_reverse _ outSq] at he
  change wordValue out u = wordValue out w
  exact eq_of_mul_inv_eq_one he

omit [DecidableEq A] in
theorem liftRelations_gen (gen : A → G) (out : A → C)
    (genSq : ∀ a, gen a * gen a = 1) (outSq : ∀ a, out a * out a = 1)
    (surj : Function.Surjective (wordValue gen))
    (rels : ∀ w, wordValue gen w = 1 → wordValue out w = 1) (a : A) :
    liftRelations gen out genSq outSq surj rels (gen a) = out a := by
  simpa [wordValue] using liftRelations_word gen out genSq outSq surj rels [a]

end LeanPapers.DirectSums.Risk.CayleyMark

