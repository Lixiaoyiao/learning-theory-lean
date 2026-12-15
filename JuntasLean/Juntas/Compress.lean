import Juntas.Scaled
import Juntas.ReuseHash
import Juntas.JointPost
import Juntas.Extra

/-! Lemma 19. The sampler below takes the actual challenge row pairs
as input. The latent error vector occurs only in the analysis. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.LWE
open Gaussian

abbrev Row (I : Type) (q : ℕ) := (I → ZMod q) × ZMod q

variable {B C H q : ℕ} [NeZero q] {M I : Type} [Fintype M] [DecidableEq M]
  [Fintype I] [DecidableEq I] {U V : ℝ} (hu : 0 < U) (hv : 0 < V)
  (m : Moduli B C H q)

def encodeSecret (s : I → ZMod q) (p : Row I q) : Row I q :=
  (p.1,dot s p.1 + p.2)

def ordinary (s : I → ZMod q) (ν : Law (ZMod q)) :=
  ((Law.uniform (I → ZMod q)).prodLaw ν).map (encodeSecret s)

def compress (D : M → Row I q) : Law (Row I q) :=
  ((iidColumns M (wrap hu q)).prodLaw (wrap hv q)).map fun z =>
    applyRows D z.1 + (0,z.2)

def publicSource (e : M → ℤ) (s : I → ZMod q) (A : M → I → ZMod q) (j : M) : Row I q :=
  (A j,dot s (A j)+(e j:ZMod q))
def residueNoise (e : M → ℤ) (z : (M → ZMod q) × ZMod q) :=
  (∑ i, (e i:ZMod q) * z.1 i) + z.2

omit [NeZero q] [DecidableEq M] [DecidableEq I] in
theorem dot_rows (A : M → I → ZMod q) (r : M → ZMod q) (s : I → ZMod q) :
    dot s (applyRows A r) = ∑ j, r j * dot s (A j) := by
  simp only [dot,applyRows,sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [NeZero q] [DecidableEq M] [DecidableEq I] in
theorem compression_identity (A : M → I → ZMod q) (e : M → ℤ) (s : I → ZMod q)
    (z : (M → ZMod q) × ZMod q) :
    applyRows (publicSource e s A) z.1 + (0,z.2) =
      encodeSecret s (applyRows A z.1,residueNoise e z) := by
  apply Prod.ext
  · simp [applyRows,publicSource,encodeSecret,Prod.fst_sum]
  change (applyRows (publicSource e s A) z.1).2 + z.2 = dot s (applyRows A z.1) + residueNoise e z
  rw [dot_rows]
  simp only [residueNoise,applyRows,Prod.snd_sum,
    Prod.smul_snd,publicSource,smul_eq_mul,mul_add,sum_add_distrib]
  rw [add_assoc]
  congr 2
  exact sum_congr rfl fun _ _ => mul_comm _ _

def repackLoss (I M : Type) [Fintype I] [Fintype M] (q : ℕ) (U : ℝ) :=
  hashLoss (q^Fintype.card I * q) (Fintype.card M) U

include m in
theorem null_compression (hU : 4 ≤ U) :
    JointClose (repackLoss I M q U) (Law.uniform (M → Row I q))
      (compress hu hv) (fun _ => Law.uniform _) := by
  let ν := (wrap hv q).map (fun y => ((0:I → ZMod q),y))
  have h := (reuse_null_seed (G := Row I q) (M := M) hu m hU).bind
    (fun _ => ν.addNoise)
  have he (D : M → Row I q) :
      ((iidColumns M (wrap hu q)).map (applyRows D)).bind ν.addNoise = compress hu hv D := by
    apply Law.ext_mean
    intro g
    simp only [compress,ν,Law.addNoise,Law.mean_map,Law.mean_bind,Law.mean_prodLaw]
  have hn : (Law.uniform _).bind ν.addNoise = Law.uniform _ := Law.plus_uniform _
  simp_rw [he,hn] at h
  simpa only [Row,Fintype.card_prod,Fintype.card_fun,ZMod.card,repackLoss] using h

include m in
theorem planted_compression (hU : 4 ≤ U) (e : M → ℤ) (s : I → ZMod q)
    (he : ∀ j, (e j:ℝ)^2 * U ≤ V) :
    JointClose (repackLoss I M q U + Fintype.card M * (6*exp (-π*(U/2))))
      (Law.uniform (M → I → ZMod q))
      (fun A => compress hu hv (publicSource e s A))
      (fun _ => ordinary s (wrap (variance_pos hu hv e univ) q)) := by
  have hh := (reuse_with_side (G := I → ZMod q) hu m hU (wrap hv q) (residueNoise e)).map
    (fun _ => encodeSecret s)
  have ht (A : M → I → ZMod q) : (keyed
      ((iidColumns M (wrap hu q)).prodLaw (wrap hv q)) (residueNoise e)
      (fun A z => applyRows A z.1) A).map (encodeSecret s) =
      compress hu hv (publicSource e s A) := by
    rw [keyed,Law.map_comp,compress]
    apply congrArg (Law.map _)
    funext z
    exact (compression_identity _ _ _ _).symm
  simp_rw [ht] at hh
  rw [Fintype.card_fun,ZMod.card] at hh
  apply hh.trans
  apply JointClose.uniform
  intro _
  have hd := weighted_close (q := q) hu hv (by linarith) e he univ
  rw [card_univ] at hd
  exact (hd.product_left (Law.uniform _)).map (encodeSecret s)

end Juntas.LWE
