import Juntas.BinaryTime
import Juntas.SparseExperiment
import Juntas.ClassesPAC

/-! Statistical and exponent parts of Theorems 4 and 7, expressed
on n=N². The conclusion includes the legality of the sparsity sequence,
the full sample count and closure under fixed polynomial overhead. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Trade
variable {r : ℕ → ℕ} {s : ℕ → ℝ} {M Q T : ℕ → ℕ}

def rows (r : ℕ → ℕ) (s : ℕ → ℝ) (M Q : ℕ → ℕ) (N : ℕ) :=
  (M N+checkCount (Q N)+2000)*blocks (r N) (s N)

structure Consequence (r : ℕ → ℕ) (s : ℕ → ℝ) (M Q T J : ℕ → ℕ) : Prop where
  grows : Tendsto (sparse r s) atTop atTop
  legal : ∀ᶠ N in atTop, sparse r s N ≤ Nat.log 2 N
  sample : Fast (sparseScale r s) J
  overhead : ∀ p : ℕ, Fast (sparseScale r s)
    (fun N => measure N (blocks (r N) (s N)) (M N) (Q N) (T N)^p)
  gap : ∀ᶠ N in atTop, challenge N (sparse r s N) (J N) (5/12)

variable {P : ∀ N : ℕ, PAC.Concept (N^2)}

theorem passive_4 (h : Sequence r s)
    (ht : Fast (learnerScale r s) T) (hm : ∀ᶠ N in atTop, M N ≤ T N)
    (hc : ∀ᶠ N in atTop, (M N:ℝ) ≤ ((N^2:ℕ):ℝ)^(s N))
    (hp : ∀ᶠ N in atTop, PAC.disjoint (N^2) (r N) ≤ P N)
    (hl : ∀ᶠ N in atTop, PAC.Passive (P N) (M N)) :
    Consequence r s M (fun _ => 0) T (fun N => (M N+400)*blocks (r N) (s N)) := by
  have hq : Little (fun _ => ((0:ℕ):ℝ)) (learnerScale r s) := by
    simp only [Nat.cast_zero]; exact h.zero_queries
  have hM := ht.mono hm
  refine ⟨h.weight_grows,h.sparse_legal,?_,h.resource hM hq ht,?_⟩
  · apply (h.trials hM (Q := fun _ => 0) hq).mono
    filter_upwards with N
    exact Nat.mul_le_mul_right _ (by omega)
  filter_upwards [h.fits,hp,hl,Sequence.sample_ok hc hM] with N hn hP hL hS
  exact (hL.parity hP hn hS).ordinary hn

theorem hybrid_7 (h : Sequence r s)
    (ht : Fast (learnerScale r s) T) (hm : ∀ᶠ N in atTop, M N ≤ T N)
    (hc : ∀ᶠ N in atTop, (M N:ℝ) ≤ ((N^2:ℕ):ℝ)^(s N))
    (hq : Little (fun N => (Q N:ℝ)) (learnerScale r s))
    (hp : ∀ᶠ N in atTop, PAC.disjoint (N^2) (r N) ≤ P N)
    (hl : ∀ᶠ N in atTop, PAC.Hybrid (P N) (M N) (Q N)) :
    Consequence r s M Q T (rows r s M Q) := by
  have hM := ht.mono hm
  refine ⟨h.weight_grows,h.sparse_legal,h.trials hM hq,h.resource hM hq ht,?_⟩
  filter_upwards [h.fits,hp,hl,Sequence.sample_ok hc hM,h.query_count hq] with N hn hP hL hS hQ
  exact (hL.parity hP hn hS hQ).ordinary hn

theorem no_cap (hr : Tendsto r atTop atTop) (hu : ∀ᶠ N in atTop, 2^r N ≤ N^2)
    (ht : Fast (fun N => √(r N:ℝ) * log ((N^2:ℕ):ℝ)) T)
    (hm : ∀ᶠ N in atTop, M N ≤ T N)
    (hp : ∀ᶠ N in atTop, PAC.disjoint (N^2) (r N) ≤ P N)
    (hl : ∀ᶠ N in atTop, PAC.Passive (P N) (M N)) :
    let s := fun N => √(r N:ℝ)
    Consequence r s M (fun _ => 0) T (fun N => (M N+400)*blocks (r N) (s N)) := by
  let s := fun N => √(r N:ℝ)
  have he : ∀ᶠ N in atTop, 1 ≤ s N :=
    (hr.eventually (eventually_ge_atTop 1)).mono
      (fun N hn => Real.one_le_sqrt.mpr (by exact_mod_cast hn))
  have hs : Sequence r s := ⟨hr,hu,he⟩
  have hf : Fast (learnerScale r s) T := by
    refine ht.rescale (by norm_num : (0:ℝ)<1) ?_
    filter_upwards [eventually_ge_atTop 1] with N hn
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (log_nonneg (by exact_mod_cast one_le_pow₀ (n := 2) hn))
  refine passive_4 hs hf hm ?_ hp hl
  filter_upwards [ht 1 (by norm_num),hm,eventually_ge_atTop 1] with N hT hM hn
  rw [rpow_def_of_pos (by positivity)]
  refine le_trans (by exact_mod_cast hM : (M N:ℝ) ≤ T N) (hT.trans_eq ?_)
  rw [one_mul,mul_comm]

end Juntas.Trade
