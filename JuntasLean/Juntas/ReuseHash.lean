import Juntas.GaussianResidue
import Juntas.MatrixRows

/-! The shared public matrix is retained inside the statistical test.
The parity key, not a full coordinate of the random multiplier, is
enough to get a unit coefficient in the hash difference. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.LWE
open Gaussian

variable {B C H q : ℕ} [NeZero q] {M : Type} [Fintype M] [DecidableEq M]
  {U : ℝ} (hu : 0 < U) (m : Moduli B C H q)

def bits (hd : 2 ∣ q) (r : M → ZMod q) := fun j => mod2 hd (r j)

theorem parity_atom (hd : 2 ∣ q) (hU : 4 ≤ U) (t : M → ZMod 2) :
    ((iidColumns M (wrap hu q)).map (bits hd)).w t ≤ parityBound U ^ Fintype.card M := by
  have he : (iidColumns M (wrap hu q)).map (bits hd) = iidColumns M (wrap hu 2) := by
    unfold iidColumns bits
    rw [Law.pi_map (fun _ : M => wrap hu q) (fun _ x => mod2 hd x)]
    simp_rw [wrap_parity hu hd]
  rw [he]
  calc
    _ ≤ ∏ _i : M, parityBound U := prod_le_prod (fun i _ => (wrap hu 2).nonneg (t i))
      (fun i _ => mod_two_bound hu hU (t i))
    _ = _ := by simp

variable {G : Type} [AddCommGroup G] [Fintype G] [Module (ZMod q) G]

include m in
theorem parity_collision (hd : 2 ∣ q) {r s : M → ZMod q} (hn : bits hd r ≠ bits hd s) :
    (Law.uniform (M → G)).prob (fun A => applyRows A r = applyRows A s) =
      1/(Fintype.card G:ℝ) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact linear_collision (i := i) (parity_unit m hd hi)

def hashLoss (size rows : ℕ) (U : ℝ) :=
  √((size:ℝ) * parityBound U ^ rows) / 2

include m in
theorem reuse_null_seed (hU : 4 ≤ U) :
    JointClose (hashLoss (Fintype.card G) (Fintype.card M) U) (Law.uniform (M → G))
      (fun A => (iidColumns M (wrap hu q)).map (applyRows A))
      (fun _ => Law.uniform G) := by
  have hd : 2 ∣ q := ⟨H,m.half⟩
  apply hash_simple _ _ (bits hd) (fun A => applyRows A) _ (parity_atom hu hd hU)
  exact fun _ _ h => (parity_collision m hd h).le

include m in
theorem reuse_with_side (hU : 4 ≤ U) (ν : Law (ZMod q))
    (tag : (M → ZMod q) × ZMod q → ZMod q) :
    JointClose (hashLoss (Fintype.card G * q) (Fintype.card M) U) (Law.uniform (M → G))
      (keyed ((iidColumns M (wrap hu q)).prodLaw ν) tag (fun A z => applyRows A z.1))
      (fun _ => (Law.uniform G).prodLaw (((iidColumns M (wrap hu q)).prodLaw ν).map tag)) := by
  have hd : 2 ∣ q := ⟨H,m.half⟩
  let K := fun z : (M → ZMod q) × ZMod q => bits hd z.1
  let μ := iidColumns M (wrap hu q)
  have he : (μ.prodLaw ν).map K = μ.map (bits hd) := by
    apply Law.ext_mean
    intro g
    rw [Law.mean_map,Law.mean_map,Law.mean_prodLaw]
    simp [K]
  have hh : hashLoss (Fintype.card G * q) (Fintype.card M) U =
      √((Fintype.card G:ℝ)*Fintype.card (ZMod q) * parityBound U^Fintype.card M)/2 := by
    simp only [hashLoss,ZMod.card,Nat.cast_mul]
  rw [hh]
  refine leakage_hash _ _ _ K _ (fun _ _ h => (parity_collision m hd h).le) ?_
  intro t
  rw [he]
  exact parity_atom hu hd hU t

end Juntas.LWE
