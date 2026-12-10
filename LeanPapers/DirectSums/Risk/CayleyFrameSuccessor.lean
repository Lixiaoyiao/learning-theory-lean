import LeanPapers.DirectSums.Risk.CayleyFrame

/-! Assemble a finite extension on each new color set into the next level. -/

namespace LeanPapers.DirectSums.Risk.CayleyMark.Frame

variable {A : Type} [DecidableEq A] {n : ℕ}

abbrev TopLevel (A : Type) (n : ℕ) := {S : Finset A // S.card = n + 1}

abbrev Lower (S : TopLevel A n) := {T : Level A n // T.val ⊆ S.val}

def lowerErase (S : TopLevel A n) (s : ↥S.val) : Lower S :=
  ⟨⟨S.val.erase s, (Finset.card_erase_of_mem s.property).trans_le (by rw [S.property]; simp)⟩,
    Finset.erase_subset _ _⟩

abbrev NontrivialGenerators (F : Frame A n) :=
  ∀ (S : Level A n) (a : A), a ∈ S.val → F.gen S a ≠ 1

/-- The group on a single new color set, with its maps to the previous level. -/
structure TopData (F : Frame A n) (S : TopLevel A n) where
  Carrier : Type
  [group : Group Carrier]
  [finite : Finite Carrier]
  gen : A → Carrier
  square (a : A) : gen a * gen a = 1
  outside {a : A} : a ∉ S.val → gen a = 1
  generates : Function.Surjective (wordValue gen)
  delete (T : Lower S) : Carrier →* F.Carrier T.val
  delete_gen (T : Lower S) (a : A) : delete T (gen a) = F.gen T.val a
  includeLower (T : Lower S) : F.Carrier T.val →* Carrier
  includeLower_gen (T : Lower S) (a : A) :
    includeLower T (F.gen T.val a) = if a ∈ T.val.val then gen a else 1

attribute [instance] TopData.group TopData.finite

abbrev Stage (A : Type) (n : ℕ) := Level A n ⊕ TopLevel A n

def stageSet : Stage A n → Finset A
  | .inl S => S.val
  | .inr S => S.val

def stage (S : Level A (n + 1)) : Stage A n :=
  if h : S.val.card ≤ n then .inl ⟨S.val,h⟩ else .inr ⟨S.val,by have := S.property; omega⟩

omit [DecidableEq A] in
theorem stage_set (S : Level A (n + 1)) : stageSet (stage S) = S.val := by
  unfold stage
  split <;> rfl

variable (F : Frame A n) (D : ∀ S : TopLevel A n, TopData F S)

def atStage : Stage A n → Type
  | .inl S => F.Carrier S
  | .inr S => (D S).Carrier

instance atStage_group (S : Stage A n) : Group (F.atStage D S) := by
  cases S with
  | inl S => exact F.group S
  | inr S => exact (D S).group

instance atStage_finite (S : Stage A n) : Finite (F.atStage D S) := by
  cases S with
  | inl S => exact F.finite S
  | inr S => exact (D S).finite

def stageGen : (S : Stage A n) → A → F.atStage D S
  | .inl S => F.gen S
  | .inr S => (D S).gen

theorem stageGen_square (S : Stage A n) (a : A) :
    F.stageGen D S a * F.stageGen D S a = 1 := by
  cases S with
  | inl S => exact F.gen_square S a
  | inr S => exact (D S).square a

theorem stageGen_outside (S : Stage A n) {a : A} (h : a ∉ stageSet S) :
    F.stageGen D S a = 1 := by
  cases S with
  | inl S => exact F.gen_outside S h
  | inr S => exact (D S).outside h

theorem stageGen_generates (S : Stage A n) : Function.Surjective (wordValue (F.stageGen D S)) := by
  cases S with
  | inl S => exact F.generates S
  | inr S => exact (D S).generates

def oldTopInter (U : Level A n) (S : TopLevel A n) : Lower S :=
  ⟨⟨U.val ∩ S.val, (Finset.card_le_card Finset.inter_subset_left).trans U.property⟩,
    Finset.inter_subset_right⟩

private theorem topInter_card {S T : TopLevel A n} (h : S ≠ T) : (S.val ∩ T.val).card ≤ n := by
  have hSub : S.val ∩ T.val ⊂ S.val := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left, fun e => h (Subtype.ext (Finset.eq_of_subset_of_card_le
      (fun _ hx => Finset.mem_inter.mp (e.symm ▸ hx) |>.2) (T.property.le.trans S.property.ge)))⟩
  have hc := Finset.card_lt_card hSub
  rw [S.property] at hc
  omega

def topInter {S T : TopLevel A n} (h : S ≠ T) : Level A n :=
  ⟨S.val ∩ T.val,topInter_card h⟩

noncomputable def stageRestrict : (S T : Stage A n) → F.atStage D S →* F.atStage D T
  | .inl S, .inl T => F.restrict S T
  | .inl S, .inr T => ((D T).includeLower (oldTopInter S T)).comp (F.restrict S (oldTopInter S T).val)
  | .inr S, .inl T => (F.restrict (oldTopInter T S).val T).comp ((D S).delete (oldTopInter T S))
  | .inr S, .inr T => if h : S = T then h ▸ MonoidHom.id _ else
      ((D T).includeLower ⟨topInter h,Finset.inter_subset_right⟩).comp
        ((D S).delete ⟨topInter h,Finset.inter_subset_left⟩)

theorem stageRestrict_gen (S T : Stage A n) (a : A) :
    F.stageRestrict D S T (F.stageGen D S a) =
      if a ∈ stageSet S ∧ a ∈ stageSet T then F.stageGen D T a else 1 := by
  rcases S with S | S <;> rcases T with T | T
  · exact F.restrict_gen S T a
  · change (D T).includeLower (oldTopInter S T) (F.restrict S (oldTopInter S T).val (F.gen S a)) = _
    rw [F.restrict_gen]
    change _ = if a ∈ S.val ∧ a ∈ T.val then (D T).gen a else 1
    by_cases h : a ∈ S.val ∧ a ∈ T.val
    · have hi : a ∈ (oldTopInter S T).val.val := Finset.mem_inter.mpr h
      rw [if_pos h,if_pos ⟨h.1,hi⟩,(D T).includeLower_gen,if_pos hi]
    · have hi : a ∉ (oldTopInter S T).val.val := fun ha => h (Finset.mem_inter.mp ha)
      rw [if_neg h,if_neg (fun hh => hi hh.2),map_one]
  · change F.restrict (oldTopInter T S).val T ((D S).delete (oldTopInter T S) ((D S).gen a)) = _
    rw [(D S).delete_gen, F.restrict_gen]
    change _ = if a ∈ S.val ∧ a ∈ T.val then F.gen T a else 1
    by_cases hS : a ∈ S.val <;> by_cases hT : a ∈ T.val <;> simp [oldTopInter,hS,hT]
  · by_cases h : S = T
    · subst T
      rw [stageRestrict,dif_pos rfl]
      change (D S).gen a = if a ∈ S.val ∧ a ∈ S.val then (D S).gen a else 1
      by_cases ha : a ∈ S.val
      · simp [ha]
      · simpa [ha] using (D S).outside ha
    · rw [stageRestrict,dif_neg h]
      change (D T).includeLower ⟨topInter h,Finset.inter_subset_right⟩
        ((D S).delete ⟨topInter h,Finset.inter_subset_left⟩ ((D S).gen a)) = _
      rw [(D S).delete_gen,(D T).includeLower_gen]
      simp [topInter,stageSet,stageGen]
      rfl

noncomputable def successor : Frame A (n + 1) where
  Carrier S := F.atStage D (stage S)
  group _ := inferInstance
  finite _ := inferInstance
  gen S := F.stageGen D (stage S)
  gen_square S := F.stageGen_square D (stage S)
  gen_outside S a h := F.stageGen_outside D (stage S) (a := a) (by rwa [stage_set])
  generates S := F.stageGen_generates D (stage S)
  restrict S T := F.stageRestrict D (stage S) (stage T)
  restrict_gen S T a := by
    simpa only [stage_set] using F.stageRestrict_gen D (stage S) (stage T) a

theorem successor_nontrivial (hF : NontrivialGenerators F)
    (hD : ∀ S a, a ∈ S.val → (D S).gen a ≠ 1) : NontrivialGenerators (F.successor D) := by
  intro S a ha
  have hm : a ∈ stageSet (stage S) := by rwa [stage_set]
  change F.stageGen D (stage S) a ≠ 1
  generalize stage S = U at hm ⊢
  cases U with
  | inl U => exact hF U a hm
  | inr U => exact hD U a hm

theorem stageSet_injective : Function.Injective (stageSet (A := A) (n := n)) := by
  rintro (S | S) (T | T) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have hS := S.property
    have hT := T.property
    change S.val = T.val at h
    rw [h] at hS
    omega
  · have hS := S.property
    have hT := T.property
    change S.val = T.val at h
    rw [← h] at hT
    omega
  · exact congrArg Sum.inr (Subtype.ext h)

theorem stageRestrict_self (S : Stage A n) : F.stageRestrict D S S = MonoidHom.id _ := by
  rcases S with S | S
  · exact F.restrict_self S
  · rw [stageRestrict,dif_pos rfl]

theorem stageRestrict_into_top {S : TopLevel A n} (U : Lower S) :
    F.stageRestrict D (.inl U.val) (.inr S) = (D S).includeLower U := by
  have h : oldTopInter U.val S = U := Subtype.ext (Subtype.ext (Finset.inter_eq_left.mpr U.property))
  change ((D S).includeLower (oldTopInter U.val S)).comp (F.restrict U.val _) = _
  rw [h,F.restrict_self,MonoidHom.comp_id]

theorem stageRestrict_outof_top {S : TopLevel A n} (U : Lower S) :
    F.stageRestrict D (.inr S) (.inl U.val) = (D S).delete U := by
  have h : oldTopInter U.val S = U := Subtype.ext (Subtype.ext (Finset.inter_eq_left.mpr U.property))
  change (F.restrict _ U.val).comp ((D S).delete (oldTopInter U.val S)) = _
  rw [h,F.restrict_self,MonoidHom.id_comp]

noncomputable def stageMarker (S U : Stage A n) (s : A) (hs : s ∉ stageSet U) (g : F.atStage D U) :
    (F.stageRestrict D S U).ker :=
  ⟨F.stageRestrict D U S g * F.stageGen D S s * (F.stageRestrict D U S g)⁻¹,
    MonoidHom.mem_ker.mpr (by simp [F.stageRestrict_gen,hs])⟩

def topMarker {S : TopLevel A n} (s : ↥S.val) (g : F.Carrier (lowerErase S s).val) :
    ((D S).delete (lowerErase S s)).ker :=
  ⟨(D S).includeLower (lowerErase S s) g * (D S).gen s *
    ((D S).includeLower (lowerErase S s) g)⁻¹,
    MonoidHom.mem_ker.mpr (by
      have hs : (s : A) ∉ (lowerErase S s).val.val := Finset.notMem_erase _ _
      simp [TopData.delete_gen,F.gen_outside _ hs])⟩

structure TopExtra {S : TopLevel A n} (s : ↥S.val) (T : Lower S) where
  map : ((D S).delete (lowerErase S s)).ker →* F.Carrier T.val
  onRange (g : F.Carrier (T.val.erase s)) :
    map (F.topMarker D s (F.restrict (T.val.erase s) (lowerErase S s).val g)) =
      (F.kernelMarker T.val s g).val
  offRange (g : F.Carrier (lowerErase S s).val)
      (hg : g ∉ (F.restrict (T.val.erase s) (lowerErase S s).val).range) :
    map (F.topMarker D s g) = 1

structure StageExtra (S T U V : Stage A n) (s : A) (hu : s ∉ stageSet U) (hv : s ∉ stageSet V) where
  map : (F.stageRestrict D S U).ker →* F.atStage D T
  onRange (g : F.atStage D V) :
    map (F.stageMarker D S U s hu (F.stageRestrict D V U g)) =
      (F.stageMarker D T V s hv g).val
  offRange (g : F.atStage D U) (hg : g ∉ (F.stageRestrict D V U).range) :
    map (F.stageMarker D S U s hu g) = 1

private theorem erase_card_le (S : Stage A n) {s : A} (h : s ∈ stageSet S) :
    ((stageSet S).erase s).card ≤ n := by
  rw [Finset.card_erase_of_mem h]
  rcases S with S | S
  · exact (Nat.sub_le _ _).trans S.property
  · change S.val.card - 1 ≤ n
    simp [S.property]

private noncomputable def stageExtra (E : Extra F)
    (ED : ∀ (S : TopLevel A n) (s : ↥S.val) (T : Lower S), (s : A) ∈ T.val.val → F.TopExtra D s T)
    (S T U V : Stage A n) (s : A) (hT : stageSet T ⊆ stageSet S) (hs : s ∈ stageSet T)
    (hU : stageSet U = (stageSet S).erase s) (hV : stageSet V = (stageSet T).erase s) :
    F.StageExtra D S T U V s (by rw [hU]; exact Finset.notMem_erase _ _)
      (by rw [hV]; exact Finset.notMem_erase _ _) := by
  classical
  by_cases he : S = T
  · subst T
    have huv : U = V := stageSet_injective (hU.trans hV.symm)
    subst V
    refine ⟨Subgroup.subtype _,?_,?_⟩
    · intro g
      rw [F.stageRestrict_self]
      rfl
    · intro g hg
      exact (hg ⟨g, by rw [F.stageRestrict_self]; rfl⟩).elim
  have hcU := erase_card_le S (hT hs)
  have hcV := erase_card_le T hs
  rw [← hU] at hcU
  rw [← hV] at hcV
  rcases U with U | U
  · rcases V with V | V
    · rcases T with T | T
      · have hv : V = T.erase s := Subtype.ext hV
        subst V
        rcases S with S | S
        · have hu : U = S.erase s := Subtype.ext hU
          subst U
          exact ⟨E.map S T s hT hs, E.onRange S T s hT hs, E.offRange S T s hT hs⟩
        · let sr : ↥S.val := ⟨s,hT hs⟩
          have hu : U = (lowerErase S sr).val := Subtype.ext hU
          subst U
          let L : Lower S := ⟨T,hT⟩
          let e := ED S sr L hs
          have hDel := F.stageRestrict_outof_top (D := D) (lowerErase S sr)
          have hInc := F.stageRestrict_into_top (D := D) (lowerErase S sr)
          let into : (F.stageRestrict D (.inr S) (.inl (lowerErase S sr).val)).ker →*
              ((D S).delete (lowerErase S sr)).ker :=
            (Subgroup.subtype _).codRestrict _ (fun g => by rw [← hDel]; exact g.property)
          have hmark (g : F.Carrier (lowerErase S sr).val) :
              into (F.stageMarker D (.inr S) (.inl (lowerErase S sr).val) s
                (Finset.notMem_erase _ _) g) = F.topMarker D sr g := by
            apply Subtype.ext
            change F.stageRestrict D (.inl (lowerErase S sr).val) (.inr S) g *
              F.stageGen D (.inr S) s *
              (F.stageRestrict D (.inl (lowerErase S sr).val) (.inr S) g)⁻¹ = _
            rw [hInc]
            rfl
          refine ⟨e.map.comp into,?_,?_⟩
          · intro g
            change e.map (into (F.stageMarker D (.inr S) (.inl (lowerErase S sr).val) s
              (Finset.notMem_erase _ _) (F.restrict (T.erase s) (lowerErase S sr).val g))) = _
            rw [hmark]
            exact e.onRange g
          · intro g hg
            change e.map (into (F.stageMarker D (.inr S) (.inl (lowerErase S sr).val) s
              (Finset.notMem_erase _ _) g)) = 1
            rw [hmark]
            exact e.offRange g hg
      · have hc := Finset.card_le_card hT
        rcases S with S | S
        · change T.val.card ≤ S.val.card at hc
          rw [T.property] at hc
          exact (Nat.not_succ_le_self n (hc.trans S.property)).elim
        · exact (he (congrArg Sum.inr (Subtype.ext (Finset.eq_of_subset_of_card_le hT
            ((S.property.trans T.property.symm).le)).symm))).elim
    · change V.val.card ≤ n at hcV
      rw [V.property] at hcV
      exact (Nat.not_succ_le_self n hcV).elim
  · change U.val.card ≤ n at hcU
    rw [U.property] at hcU
    exact (Nat.not_succ_le_self n hcU).elim

noncomputable def successorExtra (E : Extra F)
    (ED : ∀ (S : TopLevel A n) (s : ↥S.val) (T : Lower S), (s : A) ∈ T.val.val → F.TopExtra D s T) :
    Extra (F.successor D) := by
  let extra (S T : Level A (n+1)) (s : A) (hT : T.val ⊆ S.val) (hs : s ∈ T.val) :=
    F.stageExtra D E ED (stage S) (stage T) (stage (S.erase s)) (stage (T.erase s)) s
      (by simpa only [stage_set] using hT) (by simpa only [stage_set] using hs)
      (by simp only [stage_set,Level.erase]) (by simp only [stage_set,Level.erase])
  exact ⟨fun S T s hT hs => (extra S T s hT hs).map,
    fun S T s hT hs => (extra S T s hT hs).onRange,
    fun S T s hT hs => (extra S T s hT hs).offRange⟩

end LeanPapers.DirectSums.Risk.CayleyMark.Frame
