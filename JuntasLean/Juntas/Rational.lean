import Juntas.Rounding
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Juntas.Channel

/-! Finite rational realization. A rational linear projection can be
chosen strictly positive on a specified finite list of positive reals.
It preserves all the linear identities with rational coefficients. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem positive_projection (f : X → ℝ) :
    ∃ P : ℝ →ₗ[ℚ] ℝ, P 1 = 1 ∧ (∀ x, ∃ r : ℚ, P x = r) ∧
      ∀ i, 0 < f i → 0 < P (f i) := by
  let I := Module.Free.ChooseBasisIndex ℚ ℝ
  let b : Basis I ℚ ℝ := Module.Free.chooseBasis ℚ ℝ
  let F := fun (v : I → ℝ) => b.constr ℚ v
  have hc (x : ℝ) : Continuous (fun v => F v x) := by
    simp only [F,Basis.constr_apply,Finsupp.sum,Rat.smul_def]
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul (continuous_apply i)
  have he : F (fun i => b i) = LinearMap.id := by
    apply b.ext
    intro i
    simp [F]
  let S (i : X) : Set (I → ℝ) := {v | 0 < f i → 0 < F v (f i)}
  have hs (i : X) : IsOpen (S i) := by
    by_cases h : 0 < f i
    · simpa [S,h] using isOpen_lt (continuous_const (y := (0:ℝ))) (hc (f i))
    simp [S,h]
  let U := {v : I → ℝ | 0 < F v 1} ∩ ⋂ i, S i
  have ho : IsOpen U :=
    (isOpen_lt continuous_const (hc 1)).inter (isOpen_iInter_of_finite hs)
  have hu : U.Nonempty := by
    refine ⟨fun i => b i,?_,Set.mem_iInter.mpr (fun i => ?_)⟩
    · change 0 < F _ 1
      rw [he]; exact zero_lt_one
    · change 0 < f i → 0 < F _ (f i)
      rw [he]; exact id
  have hd : DenseRange (fun v : I → ℚ => fun i => (v i:ℝ)) :=
    DenseRange.piMap (f := fun _ : I => (fun x : ℚ => (x:ℝ))) fun _ => Rat.denseRange_cast
  obtain ⟨v,hv⟩ := hd.exists_mem_open ho hu
  let L := F (fun i => (v i:ℝ))
  have hl : 0 < L 1 := hv.1
  have hr (x : ℝ) : L x = ((b.constr ℚ v x : ℚ) : ℝ) := by
    simp only [L,F,Basis.constr_apply,Finsupp.sum,Rat.smul_def,Rat.cast_id]
    push_cast
    rfl
  let P := (L 1)⁻¹ • L
  refine ⟨P,?_,?_,?_⟩
  · change (L 1)⁻¹ * L 1 = 1
    exact inv_mul_cancel₀ hl.ne'
  · intro x
    refine ⟨(b.constr ℚ v 1)⁻¹ * (b.constr ℚ v x),?_⟩
    change (L 1)⁻¹ * L x = _
    rw [hr,hr]
    push_cast
    rfl
  · intro i hi
    have hL : 0 < L (f i) := (Set.mem_iInter.mp hv.2 i) hi
    exact mul_pos (inv_pos.mpr hl) hL

theorem rational_fixed (P : ℝ →ₗ[ℚ] ℝ) (hp : P 1 = 1) {x : ℝ} (hx : ∃ r : ℚ, x = r) :
    P x = x := by
  obtain ⟨r,rfl⟩ := hx
  simpa [Rat.smul_def,hp] using P.map_smul r (1:ℝ)

theorem rational_multiply (P : ℝ →ₗ[ℚ] ℝ) {x : ℝ} (hx : ∃ r : ℚ, x = r) (y : ℝ) :
    P (y*x) = P y*x := by
  obtain ⟨r,rfl⟩ := hx
  rw [mul_comm,mul_comm (P y)]
  simpa [Rat.smul_def] using P.map_smul r y

theorem rational_mix (μ : Law X) (K : X → Law Y) (hK : ∀ i, RationalLaw (K i))
    (h : RationalLaw (μ.bind K)) :
    ∃ ν : Law X, RationalLaw ν ∧ (∀ x, 0 < ν.w x ↔ 0 < μ.w x) ∧ ν.bind K = μ.bind K := by
  obtain ⟨P,hp,hr,hpos⟩ := positive_projection μ.w
  let ν : Law X := {
    w := fun i => P (μ.w i)
    nonneg := fun i => by
      rcases (μ.nonneg i).eq_or_lt with he|he
      · rw [← he,map_zero]
      exact (hpos i he).le
    total := by rw [← map_sum,μ.total,hp] }
  refine ⟨ν,fun _ => hr _,fun i => ⟨?_,hpos i⟩,?_⟩
  · intro hi
    rcases (μ.nonneg i).eq_or_lt with he|he
    · change 0 < P (μ.w i) at hi
      rw [← he,map_zero] at hi
      exact (lt_irrefl _ hi).elim
    exact he
  ext y
  refine Eq.trans ?_ (rational_fixed P hp (h y))
  change (∑ x, P (μ.w x) * (K x).w y) = P (∑ x, μ.w x * (K x).w y)
  rw [map_sum]
  exact sum_congr rfl fun x _ => (rational_multiply P (hK x y) _).symm

theorem RationalLaw.map {μ : Law X} (h : RationalLaw μ) (f : X → Y) :
    RationalLaw (μ.map f) := by
  choose a ha using h
  intro y
  refine ⟨∑ x, if f x = y then a x else 0,?_⟩
  rw [Law.map_w,Law.prob,Law.mean,Rat.cast_sum]
  apply sum_congr rfl
  intro x _
  by_cases he : f x = y <;> simp [he,ha x]

theorem RationalLaw.prod {μ : Law X} {ν : Law Y} (h : RationalLaw μ) (k : RationalLaw ν) :
    RationalLaw (μ.prodLaw ν) := by
  intro p
  obtain ⟨a,ha⟩ := h p.1
  obtain ⟨b,hb⟩ := k p.2
  exact ⟨a*b,by simp [Law.prodLaw,ha,hb]⟩

end Juntas
