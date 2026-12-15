import Juntas.Shear
import Juntas.Halves

/-! Lemma 16. Tests may depend arbitrarily on all nine input errors,
so in particular on the other two output residues. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {C H q B : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
    (σ : Noise E B) (m : Moduli B C H q)

def Centered (C : ℕ) [NeZero C] (J : ZMod q → ℝ) :=
  ∀ g : ZMod C → ℝ, ∑ a, J a * g (a.val:ZMod C) = 0

theorem class_coset (C : ℕ) [NeZero C] (a : ZMod q) :
    ∃ r : ZMod q, a = (((a.val:ZMod C).val : ℕ):ZMod q) + C*r := by
  let t : Fin q := ⟨a.val,a.val_lt⟩
  have he : low q t = a := ZMod.natCast_zmod_val a
  obtain ⟨r,hr⟩ := residue_lift (q := q) (a := t) (residue C t) rfl
  exact ⟨r,he.symm.trans hr⟩

theorem centered_from_halves (J : ZMod q → ℝ)
    (h : ∀ g : ZMod C → ℝ, ∑ i : Fin H, (J (low q i)+J (high q i))*g (residue C i) = 0)
    (m : Moduli B C H q) : Centered C J := by
  intro g
  have hz : (H:ZMod C) = 0 := by
    obtain ⟨k,hk⟩ := m.divH
    rw [hk,Nat.cast_mul,ZMod.natCast_self,zero_mul]
  rw [sum_halves m]
  simpa only [add_mul,low_val m,high_val m,Nat.cast_add,hz,add_zero,residue]
    using h g

def nineLaw := tripleLaw (tripleLaw σ.μ)
def origin := rep3 (rep3 σ.z)
def driftMean (q : ℕ) [NeZero q] (g : Nine E → ZMod q → ℝ) (x : Nine E) (a : ZMod q) :=
  avg fun v : Nine (ZMod q) => g x (a + offsetFree v (input9 σ q x))

theorem origin_mass : (nineLaw σ).w (origin σ) = σ.p^9 := by
  rw [origin,nineLaw,triple_point,triple_point,← pow_mul]
  rfl

include m in
omit [NeZero C] in
theorem invariant_drift {x : Nine E} (hx : x ≠ origin σ) (g : Nine E → ZMod q → ℝ)
    (a r : ZMod q) :
    driftMean σ q g x (a+(C:ZMod q)*r) = driftMean σ q g x a := by
  obtain ⟨w,hw⟩ := dot9_hits σ m hx
  apply avg_equiv (Equiv.addRight (r • w))
  intro v
  change g x (a+C*r+offsetFree v _) = g x (a+offsetFree (v+r • w) _)
  rw [offset_translate,hw]
  congr 1
  ring

include m in
theorem centered_effect (J : ZMod q → ℝ) (hj : Centered C J)
    (g : Nine E → ZMod q → ℝ) (x : Nine E) :
    ∑ a, J a * driftMean σ q g x a =
      if x = origin σ then ∑ a, J a * g (origin σ) a else 0 := by
  by_cases hx : x = origin σ
  · subst x
    rw [if_pos rfl]
    have hz : input9 σ q (origin σ) = 0 := above_zero σ q
    simp [driftMean,hz,avg_const]
  rw [if_neg hx]
  refine Eq.trans ?_ (hj (fun j => driftMean σ q g x j.val))
  apply sum_congr rfl
  intro a _
  obtain ⟨r,hr⟩ := class_coset C a
  exact congrArg (fun s => J a * s)
    ((congrArg (driftMean σ q g x) hr).trans (invariant_drift σ m hx g _ _))

include m in
theorem effect_of_change (J : ZMod q → ℝ) (hj : Centered C J) (g : Nine E → ZMod q → ℝ) :
    ∑ a, J a * (nineLaw σ).mean (fun x => driftMean σ q g x a) =
    σ.p^9 * ∑ a, J a * g (origin σ) a := by
  simp_rw [← Law.mean_smul]
  rw [← Law.mean_sum _ univ (fun x a => J a * driftMean σ q g x a)]
  simp_rw [centered_effect σ m J hj g]
  simp [Law.mean,mul_ite,origin_mass]

theorem uniform_free (g : Nine E → ZMod q → ℝ) :
    ∑ a, (nineLaw σ).mean (fun x => driftMean σ q g x a) =
      (nineLaw σ).mean (fun x => ∑ t, g x t) := by
  rw [← Law.mean_sum _ univ (fun x a => driftMean σ q g x a)]
  apply congrArg (nineLaw σ).mean
  funext x
  unfold driftMean
  rw [← avg_sum univ (fun v a => g x (a + offsetFree v (input9 σ q x)))]
  refine Eq.trans ?_ (avg_const (α := Nine (ZMod q)) _)
  apply congrArg avg
  funext v
  exact Equiv.sum_comp (Equiv.addRight (offsetFree v (input9 σ q x))) (g x)

end Juntas.LWE
