import Juntas.Word
import Juntas.Repaired

/-! Lemma 15, including the exact residue moments and public choice of D. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {C H q B : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
  {σ : Noise E B} (m : Moduli B C H q)

def low (q : ℕ) (a : Fin H) : ZMod q := a.val

structure Half (σ : Noise E B) (C H q : ℕ) [NeZero C] [NeZero q] where
  W : Fin H → ℝ
  P : Fin H → ℝ
  rule : Fin H → Law (ZMod q)
  reserve : ∀ a, 1/2 ≤ W a
  center_classes : ClassUniform C W
  output_classes : ClassUniform C P
  accurate : ∀ t, |P t - 1| ≤ tolerance C σ.p
  formula : ∀ g : ZMod q → ℝ, (∑ a, W a * (rule a).mean (fun D =>
      (tripleLaw σ.μ).mean fun e => g (testVal (word C (low q a) D (embed3 σ q e))))) =
    ∑ t, P t * g (low q t)

namespace Repaired
variable (A : Repaired σ C H)
def P (t : Fin H) := scatter A.W (fun a => (A.π a).bind (routeK σ C a)) t
def rule (q : ℕ) [NeZero q] (a : Fin H) : Law (ZMod q) :=
  (A.π a).bind fun z => (Law.uniform (Fin (C^23))).map fun i => (mode C a z i : ZMod q)

include m in
omit [NeZero q] in
theorem output_mod (a : Fin H) (z : Bool) (hz : 0 < (A.π a).w z) (g : ZMod C → ℝ) :
    (routeK σ C a z).mean (fun t => g (residue C t)) =
    (tripleLaw σ.μ).mean (fun e => g (residue C a + (offset C 0 (σ.digits e) : ZMod C))) := by
  rw [route_mean]
  refine Eq.trans ?_ ((Law.uniform (Fin (C^23))).mean_const _)
  apply congrArg (Law.uniform (Fin (C^23))).mean
  funext i
  apply congrArg (tripleLaw σ.μ).mean
  funext e
  apply congrArg g
  have h := congrArg (fun u : ℤ => (u:ZMod C)) (dest_mode σ m A a z hz e i)
  dsimp only at h
  push_cast at h
  unfold residue
  rw [h]
  cases z <;> simp [mode,displacement_mod]

include m in
omit [NeZero q] in
theorem balanced_output : ClassUniform C A.P := by
  intro g
  let h (j : ZMod C) (e : Tri E) := g (j + (offset C 0 (σ.digits e) : ZMod C))
  have he (a) : ((A.π a).bind (routeK σ C a)).mean (fun t => g (residue C t)) =
      (tripleLaw σ.μ).mean (h (residue C a)) := by
    rw [Law.mean_bind]
    refine Eq.trans ?_ ((A.π a).mean_const _)
    exact (A.π a).mean_congr fun z hz => A.output_mod m a z hz g
  unfold P
  rw [← scatter_mean A.W _ (fun t => g (residue C t))]
  simp_rw [he]
  rw [A.balanced (fun j => (tripleLaw σ.μ).mean (h j))]
  congr 1
  rw [← Law.mean_sum _ univ (fun e j => h j e)]
  refine Eq.trans ?_ ((tripleLaw σ.μ).mean_const _)
  apply congrArg (tripleLaw σ.μ).mean
  funext e
  exact Equiv.sum_comp (Equiv.addRight (offset C 0 (σ.digits e) : ZMod C)) g

include m in
theorem projected (g : ZMod q → ℝ) : (∑ a, A.W a * (A.rule q a).mean (fun D =>
    (tripleLaw σ.μ).mean fun e => g (testVal (word C (low q a) D (embed3 σ q e))))) =
      ∑ t, A.P t * g (low q t) := by
  unfold P
  rw [← scatter_mean A.W _ (fun t => g (low q t))]
  apply sum_congr rfl
  intro a _
  congr 1
  rw [rule,Law.mean_bind,Law.mean_bind]
  apply (A.π a).mean_congr
  intro z hz
  rw [Law.mean_map,route_mean]
  apply congrArg (Law.uniform _).mean
  funext i
  apply congrArg (tripleLaw σ.μ).mean
  funext e
  rw [displacement]
  have h := congrArg (fun u : ℤ => (u:ZMod q)) (dest_mode σ m A a z hz e i)
  dsimp only at h
  push_cast at h
  exact congrArg g h.symm

end Repaired

include m in
theorem half_interval (hp : 1/(2*C:ℝ) ≤ σ.p) : Nonempty (Half σ C H q) := by
  obtain ⟨A⟩ := repaired_exists σ m hp
  exact ⟨⟨A.W,A.P,A.rule q,A.reserve,A.balanced,A.balanced_output m,A.precise,A.projected m⟩⟩

end Juntas.LWE
