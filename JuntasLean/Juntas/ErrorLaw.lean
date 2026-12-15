import Juntas.Clip
import Juntas.MatrixRows
import Juntas.NineCode

/-! Support-independent sparse error, finite input, and recentring at
a largest atom. The translation is public. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {J R : Type} [Fintype J] [DecidableEq J] [CommRing R] [Fintype R]

theorem selected_sum (μ : Law R) (S : Finset J) (g : R → ℝ) :
    (iidColumns J μ).mean (fun x => g (∑ j ∈ S, x j)) =
    (μ.iid S.card).mean (fun x => g (∑ j, x j)) := by
  induction S using Finset.induction_on generalizing g with
  | empty => simp
  | insert i S hi ih =>
    rw [card_insert_of_notMem hi,Law.mean_iid_succ,iidColumns,Law.resample _ i]
    rw [Law.mean_comm]
    apply congrArg μ.mean
    funext x
    have he (y : J → R) : ∑ j ∈ insert i S, Function.update y i x j = x + ∑ j ∈ S, y j := by
      rw [sum_insert hi,Function.update_self]
      congr 1
      exact sum_congr rfl fun j hj => Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
    simp only [he,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    exact ih (fun y => g (x+y))

def lump (k : ℕ) (μ : Law R) :=
  ((μ.iid k).prodLaw μ).map (fun z => z.2 - 2*∑ i, z.1 i)

theorem lump_eq (μ : Law R) (S : Finset J) : sparseNoise μ S = lump S.card μ := by
  apply Law.ext_mean
  intro g
  rw [sparseNoise,sourceNoise,lump,Law.mean_map,Law.mean_map,Law.mean_prod_comm,
    Law.mean_prod_comm]
  apply congrArg μ.mean
  funext h
  exact selected_sum μ S (fun x => g (h - 2*x))

theorem lump_stable {μ ν : Law R} {ε : ℝ} (h : Close ε μ ν) (k : ℕ) :
    Close ((k+1:ℕ)*ε) (lump k μ) (lump k ν) := by
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact ((h.iid _).product h).map _

def halfRange (L k : ℕ) := (2*k+1)*L

def intLump {L k : ℕ} (z : (Fin k → Small L) × Small L) : ℤ :=
  z.2.val - 2 * ∑ i, (z.1 i).val

theorem lump_bound {L k : ℕ} (z : (Fin k → Small L) × Small L) :
    (intLump z).natAbs ≤ halfRange L k := by
  have hl : |∑ i, (z.1 i).val| ≤ (k:ℤ)*L := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    exact (sum_le_sum (fun i _ => small_abs (z.1 i))).trans_eq (by simp)
  rw [← Int.ofNat_le,Int.natCast_natAbs,intLump]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_mul]
  unfold halfRange
  push_cast
  norm_num
  linarith [small_abs z.2]

def lumpTable {L : ℕ} (μ : Law (Small L)) (k : ℕ) :=
  ((μ.iid k).prodLaw μ).map (fun z => clipInt (halfRange L k) (intLump z))

theorem lump_table_eq {L : ℕ} (μ : Law (Small L)) (k q : ℕ) [NeZero q] :
    lump k (μ.map (fun x => (x.val:ZMod q))) =
      (lumpTable μ k).map (fun x => (x.val:ZMod q)) := by
  apply Law.ext_mean
  intro g
  simp only [lump,lumpTable,Law.iid_map,Law.mean_map,Law.mean_prodLaw,
    clip_val (lump_bound _),Function.comp_apply]
  simp [intLump]

theorem largest_atom {X : Type} [Fintype X] [Nonempty X] (μ : Law X) :
    ∃ z, 1 / (Fintype.card X : ℝ) ≤ μ.w z := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ μ.w univ_nonempty
  have he : (1:ℝ) ≤ ∑ _ : X, μ.w z :=
    μ.total.symm.le.trans (sum_le_sum hz)
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  exact ⟨z,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem recenter {L B C : ℕ} (μ : Law (Small L)) (hb : 2*L ≤ B) (hc : 2*B < C) :
    ∃ (σ : Noise (Small L) B) (a : ℤ),
      σ.μ = μ ∧ 1/(2*C:ℝ) ≤ σ.p ∧ ∀ x : Small L, σ.digit x = x.val - a := by
  haveI : Nonempty (Small L) := ⟨zeroSmall _⟩
  obtain ⟨z,hz⟩ := largest_atom μ
  have hd (x : Small L) : (x.val - z.val).natAbs ≤ B := by
    have := small_bound z
    have := small_bound x
    omega
  let σ : Noise (Small L) B := ⟨μ,fun x => x.val-z.val,z,hd,fun x =>
    sub_eq_zero.trans Subtype.val_injective.eq_iff⟩
  refine ⟨σ,z.val,rfl,le_trans ?_ hz,fun x => rfl⟩
  rw [card_small]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (show 2*L+1 ≤ 2*C by omega)

end Juntas.LWE
