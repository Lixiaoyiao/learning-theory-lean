import LeanPapers.DirectSums.Risk.AgnosticAmplificationSharp
import LeanPapers.DirectSums.Risk.CayleyFrameBase
import LeanPapers.DirectSums.Risk.CayleyFrameSuccessor
import LeanPapers.DirectSums.Risk.CayleyStep
import LeanPapers.DirectSums.Risk.FrameCosetGeometry

/-! Sharp agnostic amplification, with the finite witnesses constructed in Lean. -/

namespace LeanPapers.DirectSums.Risk

namespace CayleyMark.Frame

variable {A : Type} [DecidableEq A] [Fintype A] {n : ℕ}

private noncomputable def topData (F : Frame A n) (E : Extra F) (S : TopLevel A n) : F.TopData S where
  Carrier := F.stepGroup S
  group := inferInstance
  finite := inferInstance
  gen := F.newGen S
  square := F.newGen_square S
  outside := F.newGen_outside S
  generates := F.newGen_surjective S
  delete := F.stepDelete S
  delete_gen := F.stepDelete_gen S
  includeLower := F.stepInclude S E
  includeLower_gen := F.stepInclude_gen S E

private noncomputable def topExtra (F : Frame A n) (E : Extra F) (S : TopLevel A n)
    (s : ↥S.val) (T : Lower S) (hs : (s : A) ∈ T.val.val) :
    F.TopExtra (topData F E) s T :=
  let k : MarkIndex S := ⟨s,T,hs⟩
  ⟨F.stepExtra S k, F.stepExtra_onRange S E k, F.stepExtra_offRange S E k⟩

private theorem topData_gen_ne_one (F : Frame A n) (E : Extra F) (hn : 0 < n)
    (hF : NontrivialGenerators F) (S : TopLevel A n) (a : A) (ha : a ∈ S.val) :
    (topData F E S).gen a ≠ 1 := by
  let T : Proper S := ⟨⟨{a}, by simpa using hn⟩, Finset.singleton_subset_iff.mpr ha⟩
  intro h
  change F.newGen S a = 1 at h
  have he := congrArg (F.stepDelete S T) h
  rw [F.stepDelete_gen,map_one] at he
  exact hF T.val a (Finset.mem_singleton_self a) he

/-- Finite groups and their ordinary and extra deletion maps exist at every positive level. -/
theorem exists_frame (A : Type) [DecidableEq A] [Fintype A] (m : ℕ) (hm : 0 < m) :
    ∃ F : Frame A m, Nonempty (Extra F) ∧ NontrivialGenerators F := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  clear hm
  induction n with
  | zero => exact ⟨baseFrame A,⟨baseExtra A⟩,fun S _ ha => baseFrame_gen_ne_one S ha⟩
  | succ n ih =>
    obtain ⟨F,⟨E⟩,hF⟩ := ih
    let D := topData F E
    exact ⟨F.successor D,⟨F.successorExtra D E (topExtra F E)⟩,
      F.successor_nontrivial D hF (topData_gen_ne_one F E (Nat.succ_pos n) hF)⟩

end CayleyMark.Frame

/-- For every positive dimension, a finite pseudocube has Natarajan dimension exactly one. -/
theorem finiteNatOneCubes : FiniteNatOneCubes := by
  apply CayleyMark.finiteNatOneCubes_of_frames
  intro d hd
  obtain ⟨F,hE,hF⟩ := CayleyMark.Frame.exists_frame (Fin d) d hd
  exact ⟨F,hE,fun i => hF (CayleyMark.fullLevel d) i (Finset.mem_univ i)⟩

theorem exists_finite_exactDS_natarajan_one (d : ℕ) (hd : 0 < d) :
    ∃ H : Set (Fin d → ℕ), H.Finite ∧ DS.Exact H 1 d ∧ HasNatarajanDim H 1 := by
  obtain ⟨F,⟨E⟩,hF⟩ := CayleyMark.Frame.exists_frame (Fin d) d hd
  let data := CayleyMark.finiteCosetGeometry_of_frame F E
    (fun i => hF (CayleyMark.fullLevel d) i (Finset.mem_univ i))
  letI := data.group
  letI := data.finite
  exact exists_exactDS_natarajan_one_of_finiteCosets hd data.sides data.rectangleFree data.replacement

/-- Corollary 3.3: the largest agnostic amplification is of order `min(r, √n)`. -/
theorem agnosticAmplification_sharp {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    ((1/16 : ℝ)/(2*measuredAgnosticUpperConstant))*min (r:ℝ) (Real.sqrt n) ≤
        sSup (agnosticAmplificationRatios n r) ∧
    sSup (agnosticAmplificationRatios n r) ≤
        max 8 (max (2*measuredAgnosticUpperConstant/(1/64)) 64)*min (r:ℝ) (Real.sqrt n) :=
  agnosticAmplification_sharp_of_finiteNatOneCubes finiteNatOneCubes hn hr

end LeanPapers.DirectSums.Risk
