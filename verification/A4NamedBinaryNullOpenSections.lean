import A4NamedCircleProductProbabilityBorel
import LeanPapers.DirectSums.Risk.BinaryNullCoverCompleteness

/-! Measurable families of open Cantor sets, described by exact cylinder
inclusion events. Compact cylinders turn the countable-union inclusions
into measurable tests over finite subcovers. -/

open LeanPapers.DirectSums.Risk
open Set MeasureTheory
open scoped Classical Topology

noncomputable section

namespace A4Probability

abbrev BinaryStream := ℕ → Bool
abbrev BinarySection {Ω : Type*} (U : Set (Ω × BinaryStream)) (ω : Ω) := Prod.mk ω ⁻¹' U

def wordAt (x : BinaryStream) (n : ℕ) : List Bool := List.ofFn (fun i : Fin n => x i.val)

@[simp] theorem wordAt_length (x : BinaryStream) (n : ℕ) : (wordAt x n).length = n := by simp [wordAt]

theorem mem_wordAt {x y : BinaryStream} {n : ℕ} :
    y ∈ binaryWordCylinder (wordAt x n) ↔ ∀ i : Fin n, y i.val = x i.val := by
  constructor
  · intro h i
    have hi : i.val < (wordAt x n).length := by simpa only [wordAt_length] using i.isLt
    simpa only [wordAt,List.get_eq_getElem,List.getElem_ofFn] using h ⟨i.val,hi⟩
  · intro h i
    have hi : i.val < n := by simpa only [wordAt_length] using i.isLt
    simpa only [wordAt,List.get_eq_getElem,List.getElem_ofFn] using h ⟨i.val,hi⟩

theorem wordAt_of_mem {x : BinaryStream} {w : List Bool} (h : x ∈ binaryWordCylinder w) :
    w = wordAt x w.length := by
  apply List.ext_get (by simp only [wordAt_length])
  intro i hi hj
  refine (h ⟨i,hi⟩).symm.trans ?_
  simp only [wordAt,List.get_eq_getElem,List.getElem_ofFn]

theorem open_binaryWord_basis {U : Set BinaryStream} (hU : IsOpen U) (x : BinaryStream) (hx : x ∈ U) :
    ∃ w, x ∈ binaryWordCylinder w ∧ binaryWordCylinder w ⊆ U := by
  obtain ⟨F,V,hV,hCover⟩ := isOpen_pi_iff.mp hU x hx
  let n := F.sup Nat.succ
  refine ⟨wordAt x n,mem_wordAt.mpr (fun _ => rfl),fun y hy => hCover ?_⟩
  intro i hi
  have hin : i < n := Finset.le_sup (f := Nat.succ) hi
  exact ((mem_wordAt.mp hy) ⟨i,hin⟩).symm ▸ (hV i hi).2

theorem isClopen_binaryWordCylinder (w : List Bool) : IsClopen (binaryWordCylinder w) := by
  have he : binaryWordCylinder w = ⋂ i : Fin w.length, {x : BinaryStream | x i.val = w.get i} := by
    ext x
    simp only [binaryWordCylinder,mem_setOf_eq,mem_iInter]
  rw [he]
  exact ⟨isClosed_iInter (fun i => isClosed_eq (continuous_apply i.val) continuous_const),
    isOpen_iInter_of_finite (fun i => by
      change IsOpen ((fun x : BinaryStream => x i.val) ⁻¹' ({w.get i} : Set Bool))
      exact (isOpen_discrete _).preimage (continuous_apply i.val))⟩

/-- A family of open sections together with measurable inclusion of every
finite-word cylinder. -/
structure MeasurableOpenSections {Ω : Type*} [MeasurableSpace Ω] (U : Set (Ω × BinaryStream)) : Prop where
  open_section : ∀ ω, IsOpen (BinarySection U ω)
  measurable_cylinder : ∀ w, MeasurableSet {ω | binaryWordCylinder w ⊆ BinarySection U ω}

namespace MeasurableOpenSections

variable {Ω : Type*} [MeasurableSpace Ω] {U V : Set (Ω × BinaryStream)}

theorem measurableSet (hU : MeasurableOpenSections U) : MeasurableSet U := by
  have he : U = ⋃ w : List Bool, {ω | binaryWordCylinder w ⊆ BinarySection U ω} ×ˢ binaryWordCylinder w := by
    ext p
    constructor
    · intro hp
      obtain ⟨w,hw,hs⟩ := open_binaryWord_basis (hU.open_section p.1) p.2 hp
      exact mem_iUnion.mpr ⟨w,hs,hw⟩
    · intro hp
      obtain ⟨w,hs,hw⟩ := mem_iUnion.mp hp
      exact hs hw
  rw [he]
  exact MeasurableSet.iUnion (fun w => (hU.measurable_cylinder w).prod (measurableSet_binaryWordCylinder w))

theorem rectangle {A : Set Ω} {C : Set BinaryStream} (hA : MeasurableSet A) (hC : IsOpen C) :
    MeasurableOpenSections (A ×ˢ C) := by
  have hEq (ω : Ω) : BinarySection (A ×ˢ C) ω = if ω ∈ A then C else ∅ := by
    ext x
    by_cases hω : ω ∈ A <;> simp [BinarySection,hω]
  refine ⟨fun ω => ?_,fun w => ?_⟩
  · rw [hEq]
    split
    · exact hC
    · exact isOpen_empty
  · by_cases h₀ : binaryWordCylinder w ⊆ (∅ : Set BinaryStream)
    · have he : {ω | binaryWordCylinder w ⊆ BinarySection (A ×ˢ C) ω} = univ :=
        eq_univ_of_forall (fun _ => h₀.trans (empty_subset _))
      exact he.symm ▸ MeasurableSet.univ
    · by_cases h₁ : binaryWordCylinder w ⊆ C
      · have he : {ω | binaryWordCylinder w ⊆ BinarySection (A ×ˢ C) ω} = A := by
          ext ω
          simp only [mem_setOf_eq,hEq]
          by_cases hω : ω ∈ A <;> simp only [hω,if_true,if_false,h₀,h₁]
        exact he.symm ▸ hA
      · have he : {ω | binaryWordCylinder w ⊆ BinarySection (A ×ˢ C) ω} = ∅ := by
          ext ω
          simp only [mem_setOf_eq,hEq,mem_empty_iff_false]
          by_cases hω : ω ∈ A <;> simp only [hω,if_true,if_false,h₀,h₁]
        exact he.symm ▸ MeasurableSet.empty

theorem inter (hU : MeasurableOpenSections U) (hV : MeasurableOpenSections V) :
    MeasurableOpenSections (U ∩ V) := by
  refine ⟨fun ω => (hU.open_section ω).inter (hV.open_section ω),fun w => ?_⟩
  have he : {ω | binaryWordCylinder w ⊆ BinarySection (U ∩ V) ω} =
      {ω | binaryWordCylinder w ⊆ BinarySection U ω} ∩ {ω | binaryWordCylinder w ⊆ BinarySection V ω} := by
    ext ω
    exact subset_inter_iff
  rw [he]
  exact (hU.measurable_cylinder w).inter (hV.measurable_cylinder w)

theorem union {ι : Type*} [Countable ι] (A : ι → Set (Ω × BinaryStream)) (hA : ∀ i, MeasurableOpenSections (A i)) :
    MeasurableOpenSections (⋃ i, A i) := by
  refine ⟨fun ω => ?_,fun w => ?_⟩
  · rw [show BinarySection (⋃ i, A i) ω = ⋃ i, BinarySection (A i) ω from preimage_iUnion]
    exact isOpen_iUnion (fun i => (hA i).open_section ω)
  let word (a : ι × List Bool) := binaryWordCylinder a.2
  let Seen (a : ι × List Bool) := {ω | word a ⊆ BinarySection (A a.1) ω}
  let Covers := {F : Finset (ι × List Bool) // binaryWordCylinder w ⊆ ⋃ a ∈ F, word a}
  have he : {ω | binaryWordCylinder w ⊆ BinarySection (⋃ i, A i) ω} =
      ⋃ F : Covers, ⋂ a : (F.val : Set (ι × List Bool)), Seen a.val := by
    ext ω
    constructor
    · intro hω
      let Available := {a : ι × List Bool // ω ∈ Seen a}
      have hCover : binaryWordCylinder w ⊆ ⋃ a : Available, word a.val := by
        intro x hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp (hω hx)
        obtain ⟨p,hp,hSub⟩ := open_binaryWord_basis ((hA i).open_section ω) x hi
        exact mem_iUnion.mpr ⟨⟨(i,p),hSub⟩,hp⟩
      obtain ⟨F,hF⟩ := (isClopen_binaryWordCylinder w).isClosed.isCompact.elim_finite_subcover
        (fun a : Available => word a.val) (fun a => (isClopen_binaryWordCylinder a.val.2).isOpen) hCover
      let G := F.map (Function.Embedding.subtype (fun a : ι × List Bool => ω ∈ Seen a))
      have hG : binaryWordCylinder w ⊆ ⋃ a ∈ G, word a := by
        intro x hx
        obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (hF hx)
        exact mem_iUnion₂.mpr ⟨a.val,Finset.mem_map.mpr ⟨a,ha,rfl⟩,hx⟩
      refine mem_iUnion.mpr ⟨⟨G,hG⟩,mem_iInter.mpr fun a => ?_⟩
      obtain ⟨b,_,hb⟩ := Finset.mem_map.mp a.property
      exact hb ▸ b.property
    · intro hω
      obtain ⟨F,hF⟩ := mem_iUnion.mp hω
      intro x hx
      obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (F.property hx)
      exact mem_iUnion.mpr ⟨a.1,(mem_iInter.mp hF ⟨a,ha⟩) hx⟩
  rw [he]
  exact MeasurableSet.iUnion (fun F => MeasurableSet.iInter (fun a => (hA a.val.1).measurable_cylinder a.val.2))

end MeasurableOpenSections

#print axioms MeasurableOpenSections.union

end A4Probability
