import LeanPapers.DirectSums.DSOrdinaryExtrema
import LeanPapers.DirectSums.Risk.RepeatedLower

/-! Ordinary DS dimension of the actual repeated concept class in Corollary 3.3. -/

namespace LeanPapers.DirectSums.Risk

open scoped Classical

/-- Separate the first coordinate from the remaining coordinates of a row. -/
def headTailRow {A : Type*} {r : ℕ} (v : Fin (r+1) → A) : A × (Fin r → A) :=
  (v 0,fun i => v i.succ)

theorem headTailRow_injective {A : Type*} {r : ℕ} :
    Function.Injective (headTailRow (A := A) (r := r)) := by
  intro x y h
  funext i
  exact Fin.cases (congrArg Prod.fst h) (fun j => congrFun (congrArg Prod.snd h) j) i

/-- Under the head-tail identification, a repeated concept is an independent
product of its first concept and the remaining repeated concept. -/
theorem conceptPower_headTail {X Y : Type*} {H : Set (X → Y)} {r : ℕ}
    {f : (Fin (r+1) → X) → Fin (r+1) → Y} (hf : f ∈ conceptPower H (r+1)) :
    ∃ g ∈ DS.product H (conceptPower H r), ∀ x, headTailRow (f x) = g (headTailRow x) := by
  obtain ⟨h,hh,rfl⟩ := hf
  let tail (t : Fin r → X) (i : Fin r) := h i.succ (t i)
  exact ⟨fun x => (h 0 x.1,tail x.2),⟨h 0,hh 0,tail,⟨fun i => h i.succ,fun i => hh i.succ,rfl⟩,rfl⟩,
    fun _ => rfl⟩

theorem conceptPower_succ_dsWitness {X Y : Type*} {H : Set (X → Y)} {r n : ℕ}
    (h : DS.HasDim (conceptPower H (r+1)) 1 n) :
    DS.HasDim (DS.product H (conceptPower H r)) 1 n := by
  classical
  obtain ⟨x,V,hV,hFit⟩ := h
  let row (u : Fin n → Fin (r+1) → Y) (i : Fin n) := headTailRow (u i)
  have hinj : Function.Injective row := fun a b h =>
    funext fun i => headTailRow_injective (congrFun h i)
  refine ⟨⟨headTailRow ∘ x,headTailRow_injective.comp x.injective⟩,V.image row,
    ⟨hV.nonempty.image _,?_⟩,?_⟩
  · intro a ha i
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨e,he,hE⟩ := hV.fiber b hb i
    exact ⟨row ∘ e,hinj.comp he,fun t =>
      ⟨Finset.mem_image_of_mem _ (hE t).1,fun j hj => congrArg headTailRow ((hE t).2 j hj)⟩⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f,hf,hfB⟩ := hFit b hb
    obtain ⟨g,hg,hG⟩ := conceptPower_headTail hf
    exact ⟨g,hg,fun i => (congrArg headTailRow (hfB i)).trans (hG (x i))⟩

/-- The DS bound for the actual class of repeated whole-vector predictions. -/
theorem conceptPower_dsAtMost {X Y : Type*} {H : Set (X → Y)} {d : ℕ}
    (hD : DS.AtMost H 1 d) (r : ℕ) : DS.AtMost (conceptPower H r) 1 (2*r*d) := by
  induction r with
  | zero =>
    intro n hn
    by_contra h
    have hpos : 0 < n := by omega
    obtain ⟨_,V,hV,_⟩ := hn
    obtain ⟨v,hv⟩ := hV.nonempty
    obtain ⟨w,hw,hne,_⟩ := (DS.cube_one_iff.mp hV).2 v hv ⟨0,hpos⟩
    exact hne (funext fun _ => funext fun i => i.elim0)
  | succ r ih =>
    intro n hn
    have hp := conceptPower_succ_dsWitness hn
    by_cases hd : 0 < d
    · have h := DS.ordinary_product_bound_left hd hD ih n hp
      rw [Nat.mul_succ,Nat.add_mul]
      exact h.trans ((Nat.sub_le _ _).trans_eq (Nat.add_comm _ _))
    · have hzero : d = 0 := by omega
      subst d
      exact ih n (DS.capped_second_projection hD.labelCap_one_of_zero
        (by decide : 1 ≤ 1) (by decide : 1*1 < 1+1) hp)

/-- Finite ordinary marginal dimension gives a finite attained product dimension,
even for infinite input and label spaces. -/
theorem conceptPower_exists_exactDS {X Y : Type*} {H : Set (X → Y)} {d : ℕ}
    (hH : H.Nonempty) (hD : DS.AtMost H 1 d) (r : ℕ) :
    ∃ e ≤ 2*r*d, DS.Exact (conceptPower H r) 1 e := by
  classical
  let p := DS.HasDim (conceptPower H r) 1
  let e := Nat.findGreatest p (2*r*d)
  obtain ⟨f,hf⟩ := conceptPower_nonempty hH r
  let row : Fin 0 → Fin r → Y := Fin.elim0
  have hz : p 0 := by
    exact ⟨⟨Fin.elim0,fun i => i.elim0⟩,{row},
      ⟨⟨row,Finset.mem_singleton_self row⟩,fun _ _ i => i.elim0⟩,fun _ _ => ⟨f,hf,fun i => i.elim0⟩⟩
  exact ⟨e,Nat.findGreatest_le _,Nat.findGreatest_spec (Nat.zero_le _) hz,
    fun n hn => Nat.le_findGreatest (conceptPower_dsAtMost hD r n hn) hn⟩

/-- A marginal witness of length `d+1` can be pinned once and copied along
all axes of the repeated input space. -/
theorem conceptPower_ds_lower_of_succ {X Y : Type*} {H : Set (X → Y)} {d r : ℕ}
    (hD : DS.HasDim H 1 (d+1)) :
    DS.HasDim (conceptPower H r) 1 (r*d) := by
  classical
  obtain ⟨x,y,hSlice⟩ := hD.pin
  obtain ⟨z,V,hV,hFit⟩ := hSlice
  let point (i : Option (Fin d)) := i.elim x z
  have hreal : ∀ a ∈ V, ∃ h ∈ H, h (point none) = y ∧
      ∀ i, h (point (some i)) = a i := by
    intro a ha
    obtain ⟨f,hf,hF⟩ := hFit a ha
    exact ⟨f,hf.1,hf.2,fun i => (hF i).symm⟩
  obtain ⟨W,p,hW,hP⟩ := exists_anchoredCube_power (r := r) hV point y hreal
  have hInjective : Function.Injective (fun i => p (some i)) := by
    intro i j hp
    by_contra hij
    obtain ⟨w,hw⟩ := hW.nonempty
    obtain ⟨v,hv,hne,hOff⟩ := (DS.cube_one_iff.mp hW).2 w hw i
    obtain ⟨f,_,_,hf⟩ := hP v hv
    obtain ⟨g,_,_,hg⟩ := hP w hw
    apply hne (DS.eq_of_sameOff_of_eq hOff ?_)
    change p (some i) = p (some j) at hp
    rw [← hf i,← hg i,hp,hf j,hg j]
    exact hOff j (Ne.symm hij)
  exact ⟨⟨fun i => p (some i),hInjective⟩,W,hW,fun a ha => by
    obtain ⟨f,hf,_,hF⟩ := hP a ha
    exact ⟨f,hf,fun i => (hF i).symm⟩⟩

end LeanPapers.DirectSums.Risk

