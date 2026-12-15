import Juntas.Joint

/-! Contraction of public-seed bounds and retaining only the average. -/
noncomputable section
open Finset
namespace Juntas
variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
    {p : Law A} {K L M : A → Law X} {ε δ : ℝ}

theorem JointClose.trans (h : JointClose ε p K L) (k : JointClose δ p L M) :
    JointClose (ε+δ) p K M := by
  intro g hg
  exact le_trans (abs_sub_le _ _ _) (add_le_add (h g hg) (k g hg))

theorem JointClose.weaken (h : JointClose ε p K L) (k : ε ≤ δ) :
    JointClose δ p K L := fun g hg => (h g hg).trans k

theorem JointClose.symm (h : JointClose ε p K L) : JointClose ε p L K :=
  fun g hg => by rw [abs_sub_comm]; exact h g hg

theorem JointClose.uniform (h : ∀ a, Close ε (K a) (L a)) :
    JointClose ε p K L := fun _ hg => p.mean_abs_diff fun a => h a _ (hg a)

theorem JointClose.map (h : JointClose ε p K L) (f : A → X → Y) :
    JointClose ε p (fun a => (K a).map (f a)) (fun a => (L a).map (f a)) := by
  intro g hg
  simp only [Law.mean_map]
  exact h _ fun a _ => hg a _

theorem JointClose.bind (h : JointClose ε p K L) (f : A → X → Law Y) :
    JointClose ε p (fun a => (K a).bind (f a)) (fun a => (L a).bind (f a)) := by
  intro g hg
  simp only [Law.mean_bind]
  exact h _ fun a x => (f a x).test_mean (hg a)

theorem JointClose.forget {ν : Law X} (h : JointClose ε p K (fun _ => ν)) :
    Close ε (p.bind K) ν := by
  simpa only [Law.bind_const] using h.ignore

theorem JointClose.reuse {ν : Law X} (h : JointClose ε p K (fun _ => ν)) (m : ℕ) :
    Close (m*ε) (p.bind fun a => (K a).iid m) (ν.iid m) :=
  (h.iid m).forget

end Juntas
