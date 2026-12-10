import LeanPapers.DirectSums.Graph
import LeanPapers.DirectSums.Risk.MarginContraction

/-! Graph dimension supplies entropy bounds for the actual labeled loss class. -/

namespace LeanPapers.DirectSums.Risk

open scoped Classical

noncomputable def booleanLoss {X Y : Type*} (f : X → Y) (z : X × Y) : Bool :=
  decide (f z.1 ≠ z.2)

def partialGraphLossClass {X Y : Type*} (H : Set (X → Y)) : Set (X × Y → Option Bool) :=
  (fun f z => some (booleanLoss f z)) '' H

theorem partialGraphLossClass_vcAtMost {X Y : Type*} {H : Set (X → Y)} {d : ℕ}
    (h : ∀ m (x : Fin m → X), GraphShatters H x → m ≤ d) :
    partialVCAtMost (partialGraphLossClass H) d := by
  intro m z hz
  apply h m (fun i => (z i).1)
  refine ⟨fun i => (z i).2,fun b => ?_⟩
  obtain ⟨_,⟨f,hf,rfl⟩,he⟩ := hz (fun i => !(b i))
  refine ⟨f,hf,fun i => ?_⟩
  have hi := Option.some.inj (he i)
  cases bi : b i <;> simp [booleanLoss,bi] at hi ⊢ <;> assumption

theorem graphLoss_dyadic_cover {X Y : Type*} [Fintype X] [Fintype Y]
    {H : Set (X → Y)} {d : ℕ} (hd : 0 < d) (h : HasGraphDim H d)
    (p : Law (X × Y)) (j : ℕ) :
    ∃ A : Finset (X × Y → Bool), (A.card:ℝ) ≤ Real.exp (8192*(d:ℝ)*((j:ℝ)+2)^2) ∧
      ∀ f ∈ H, ∃ a ∈ A, p.expect (fun z => error (a z) (booleanLoss f z)) ≤ (1/2:ℝ)^j := by
  obtain ⟨C,hC,hcov⟩ := exists_partialVC_dyadic_disambiguation hd (partialGraphLossClass_vcAtMost h.2) p j
  refine ⟨C,hC,fun f hf => ?_⟩
  exact hcov (fun z => some (booleanLoss f z)) ⟨f,hf,rfl⟩

end LeanPapers.DirectSums.Risk
