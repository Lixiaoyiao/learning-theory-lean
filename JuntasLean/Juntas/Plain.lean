import Juntas.Geometry
import Juntas.EdgeRepair
import Juntas.Channel

/-! The plain convolution on the lower half. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {B C H q : ℕ} {E : Type} [Fintype E]

def dest (a : Fin H) (w : ℤ) : Fin H :=
  if h : ∃ t : Fin H, (t.val:ℤ) = a.val + w then h.choose else a

theorem dest_eq {a t : Fin H} {w : ℤ} (h : (t.val:ℤ) = a.val + w) : dest a w = t := by
  have hh : ∃ u : Fin H, (u.val:ℤ) = a.val + w := ⟨t,h⟩
  rw [dest,dif_pos hh]
  exact Fin.ext (by exact_mod_cast hh.choose_spec.trans h.symm)

@[simp] theorem dest_zero (a : Fin H) : dest a 0 = a := dest_eq (by simp)

def plain (C : ℕ) (a : Fin H) : ℝ := if mid (radius C) a then 1 else 0

theorem plain_range (C : ℕ) (a : Fin H) : 0 ≤ plain C a ∧ plain C a ≤ 1 := by
  unfold plain; split <;> norm_num

def hits (C : ℕ) (t : Fin H) (w : ℤ) : ℝ :=
  ∑ a : Fin H, plain C a * if dest a w = t then 1 else 0

theorem hits_le (C : ℕ) (t : Fin H) {w : ℤ} (hw : |w| < (radius C : ℤ)) :
    hits C t w ≤ 1 := by
  unfold hits
  by_cases h : ∃ a : Fin H, mid (radius C) a ∧ dest a w = t
  · obtain ⟨a,ha,ht⟩ := h
    rw [sum_eq_single a]
    · simp [plain,ha,ht]
    · intro b _ hn
      by_cases hb : mid (radius C) b
      · have he : dest b w ≠ t := by
          intro he
          obtain ⟨u,hu⟩ := plain_safe a ha w hw
          obtain ⟨v,hv⟩ := plain_safe b hb w hw
          rw [dest_eq hu] at ht
          rw [dest_eq hv] at he
          subst u; subst v
          exact hn (Fin.ext (by omega))
        simp [he]
      simp [plain,hb]
    simp
  · rw [sum_eq_zero]
    · norm_num
    intro a _
    by_cases ha : mid (radius C) a
    · simp [show dest a w ≠ t from fun ht => h ⟨a,ha,ht⟩]
    simp [plain,ha]

theorem hits_deep (C : ℕ) (t : Fin H) (ht : mid (2*radius C) t)
    {w : ℤ} (hw : |w| < (radius C : ℤ)) : hits C t w = 1 := by
  refine le_antisymm (hits_le C t hw) ?_
  obtain ⟨a,ha,he⟩ := plain_cover t ht w hw
  unfold hits
  apply le_trans _ (single_le_sum (f := fun x => plain C x *
    (if dest x w = t then 1 else 0)) (fun x _ => mul_nonneg
      (plain_range _ _).1 (by split <;> norm_num)) (mem_univ a))
  simp [dest_eq he.symm,plain,ha]

variable (σ : Noise E B)

def plainK (σ : Noise E B) (C : ℕ) (a : Fin H) :=
  (tripleLaw σ.μ).map fun e => dest a (offset C 0 (σ.digits e))

def load (σ : Noise E B) (C : ℕ) := scatter (plain (H := H) C) (plainK σ C)

theorem plain_convolve (C : ℕ) (t : Fin H) :
    load σ C t = (tripleLaw σ.μ).mean fun e => hits C t (offset C 0 (σ.digits e)) := by
  rw [load,scatter]
  unfold hits
  rw [Law.mean_sum]
  apply sum_congr rfl
  intro a _
  rw [plainK,Law.map_w,Law.prob,Law.mean_smul]
  apply congrArg (fun z => plain C a * z)
  apply congrArg (tripleLaw σ.μ).mean
  funext x
  by_cases h : dest a (offset C 0 (σ.digits x)) = t <;> simp [h]

theorem load_le (hb : 2*B < C) (t : Fin H) : load σ C t ≤ 1 := by
  rw [plain_convolve]
  apply Law.mean_le
  intro e
  apply hits_le
  simpa only [radius,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using σ.plain_lt hb e

theorem load_deep (hb : 2*B < C) (t : Fin H) (ht : mid (2*radius C) t) :
    load σ C t = 1 := by
  rw [plain_convolve]
  refine Eq.trans ?_ ((tripleLaw σ.μ).mean_const 1)
  apply congrArg (tripleLaw σ.μ).mean
  funext e
  apply hits_deep _ _ ht
  simpa only [radius,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using σ.plain_lt hb e

theorem load_missing (hb : 2*B < C) (t : Fin H) :
    (1-plain C t)*σ.p^3 ≤ 1-load σ C t := by
  let μ := tripleLaw σ.μ
  let F e := hits C t (offset C 0 (σ.digits e))
  have he : 1-load σ C t = μ.mean (fun e => 1 - F e) := by
    rw [Law.mean_sub,Law.mean_const,plain_convolve]
  rw [he]
  have hu (e) : 0 ≤ 1 - F e := sub_nonneg.mpr (hits_le C t
    (by simpa only [radius,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using σ.plain_lt hb e))
  have hx : F (rep3 σ.z) = plain C t := by simp [F,hits,offset,radix,mul_ite]
  have hh := μ.lower_of_good (g := fun e => 1-F e) (p := 1-plain C t)
    (fun e => e = rep3 σ.z) hu (by rintro e rfl; simp only [hx,le_refl])
  rw [Law.prob_point,show μ.w (rep3 σ.z) = σ.p^3 from triple_point _ _,mul_comm] at hh
  exact hh

theorem total_missing (hb : 2*B < C) (H : ℕ) :
    ∑ t : Fin H, (1-load σ C t) ≤ 4*(radius C:ℝ) := by
  let f t := ¬mid (2*radius C) (t : Fin H)
  calc
    _ ≤ ∑ t : Fin H, if f t then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro t _
      split
      · have ht : 0 ≤ load σ C t := by
          unfold load scatter
          exact sum_nonneg fun a _ => mul_nonneg (plain_range C a).1 ((plainK σ C a).nonneg t)
        linarith
      rename_i hh
      rw [load_deep σ hb t (not_not.mp hh),sub_self]
    _ ≤ _ := by
      rw [sum_boole]
      have hh := boundary_card (2*radius C) H
      change ((univ.filter (fun t : Fin H => ¬mid (2*radius C) t)).card : ℝ) ≤ _
      exact_mod_cast (by omega : (univ.filter (fun t : Fin H => ¬mid (2*radius C) t)).card ≤
        4*radius C)

end Juntas.LWE
