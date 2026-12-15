import Juntas.SparseKit
import Juntas.BinaryReduction
import Juntas.Realizations
import Juntas.Polynomial

/-! Theorems 4 and 7 as conditional lower bounds on n=N².
The source assumption is indexed by the particular sparse parameter
sequence. It is only used for growing k with k ≤ log₂ N. -/
noncomputable section
open Filter Real
open scoped Topology Classical
namespace Juntas.Trade
open Resource

structure Packet (N : ℕ) where
  rows : ℕ
  test : SparseTest N rows

abbrev SparseModel := Model Packet

def rateK (k : ℕ → ℕ) (N : ℕ) := k N * log (N:ℝ)

def Wins (F : ∀ N, Packet N) (k : ℕ → ℕ) :=
  ∀ᶠ N in atTop, Breaks N (k N) (F N).rows (F N).test

def S (C : SparseModel) (k : ℕ → ℕ) :=
  Tendsto k atTop atTop → (∀ᶠ N in atTop, k N ≤ Nat.log 2 N) →
    ∀ F, C.BelowScale F (rateK k) → ¬ Wins F k

def PolyS (C : SparseModel) (k : ℕ → ℕ) :=
  Tendsto k atTop atTop → (∀ᶠ N in atTop, k N ≤ Nat.log 2 N) →
    ∀ F B, C.runs F B → Poly B → ¬ Wins F k

variable {r M Q T : ℕ → ℕ} {s : ℕ → ℝ}
    {P : ∀ N : ℕ, PAC.Concept (N^2)}
    {C : SparseModel}

abbrev PassiveFamily (M : ℕ → ℕ) := ∀ N, PassiveMachine (N^2) (M N)
abbrev QueryFamily (M Q : ℕ → ℕ) := ∀ N, QueryMachine (N^2) (M N) (Q N)

def size (r : ℕ → ℕ) (s : ℕ → ℝ) (M Q T : ℕ → ℕ) (N : ℕ) :=
  measure N (blocks (r N) (s N)) (M N) (Q N) (T N)

def asPacket {N r m : ℕ} {s : ℝ} (V : Setup N r s) (A : PassiveMachine (N^2) m) (v : ℕ) :
    Packet N := ⟨_,V.detect A v⟩

structure PassiveRun (C : SparseModel) (r : ℕ → ℕ) (s : ℕ → ℝ) (T : ℕ → ℕ)
    (A : PassiveFamily M) where
  F : ∀ N, Packet N
  construction : ∀ᶠ N in atTop, ∃ V : Setup N (r N) (s N), F N = asPacket V (A N) 400
  cost : C.PolynomialIn F (size r s M (fun _ => 0) T)

structure QueryRun (C : SparseModel) (r : ℕ → ℕ) (s : ℕ → ℝ) (T : ℕ → ℕ)
    (A : QueryFamily M Q) where
  F : ∀ N, Packet N
  construction : ∀ᶠ N in atTop, ∃ V : Setup N (r N) (s N),
    F N = asPacket V (A N).simulate 2000
  cost : C.PolynomialIn F (size r s M Q T)

theorem packet_exists (h : Sequence r s) (A : PassiveFamily M) (v : ℕ) :
    ∃ F : ∀ N, Packet N, ∀ᶠ N in atTop, ∃ V : Setup N (r N) (s N), F N = asPacket V (A N) v := by
  let F (N : ℕ) : Packet N :=
    if h : Fits N (r N) (s N) then asPacket (Classical.choice (setup_exists h)) (A N) v
    else ⟨0,fun _ => 0⟩
  refine ⟨F,?_⟩
  filter_upwards [h.fits] with N hh
  exact ⟨Classical.choice (setup_exists hh),dif_pos hh⟩

variable {A : PassiveFamily M} {B : QueryFamily M Q}

theorem PassiveRun.advantage (V : PassiveRun C r s T A) (h : Sequence r s)
    (hm : Fast (learnerScale r s) M)
    (hc : ∀ᶠ N in atTop, (M N:ℝ) ≤ ((N^2:ℕ):ℝ)^(s N))
    (hp : ∀ᶠ N in atTop, PAC.disjoint (N^2) (r N) ≤ P N)
    (ha : ∀ᶠ N in atTop, passiveGood (A N) (P N)) :
    Wins V.F (sparse r s) := by
  filter_upwards [h.fits,Sequence.sample_ok hc hm,V.construction,hp,ha] with N hn hs hx hP hl
  obtain ⟨U,hU⟩ := hx
  rw [hU]
  exact U.passive (A N) hn hs hP hl

theorem lower_4 (V : PassiveRun C r s T A) (h : Sequence r s)
    (hS : S C (sparse r s))
    (ht : Fast (learnerScale r s) T) (hm : ∀ᶠ N in atTop, M N ≤ T N)
    (hc : ∀ᶠ N in atTop, (M N:ℝ) ≤ ((N^2:ℕ):ℝ)^(s N))
    (hp : ∀ᶠ N in atTop, PAC.disjoint (N^2) (r N) ≤ P N) :
    ¬ (∀ᶠ N in atTop, passiveGood (A N) (P N)) := by
  have hz : Little (fun _ => ((0:ℕ):ℝ)) (learnerScale r s) := by
    simp only [Nat.cast_zero]; exact h.zero_queries
  exact fun ha => hS h.weight_grows h.sparse_legal V.F
    (V.cost.fast (h.resource (ht.mono hm) hz ht)) (V.advantage h (ht.mono hm) hc hp ha)

theorem lower_7 (V : QueryRun C r s T B) (h : Sequence r s)
    (hS : S C (sparse r s)) (ht : Fast (learnerScale r s) T)
    (hm : ∀ᶠ N in atTop, M N ≤ T N)
    (hc : ∀ᶠ N in atTop, (M N:ℝ) ≤ ((N^2:ℕ):ℝ)^(s N))
    (hq : Little (fun N => (Q N:ℝ)) (learnerScale r s))
    (hp : ∀ᶠ N in atTop, PAC.disjoint (N^2) (r N) ≤ P N) :
    ¬ (∀ᶠ N in atTop, (B N).good (P N)) := by
  intro hB
  apply hS h.weight_grows h.sparse_legal V.F (V.cost.fast (h.resource (ht.mono hm) hq ht))
  filter_upwards [h.fits,Sequence.sample_ok hc (ht.mono hm),V.construction,hp,hB,
    h.query_count hq] with N hn hs hx hP hl hQ
  obtain ⟨U,hU⟩ := hx
  rw [hU]
  simp only [asPacket,sparse]
  have he := U.query (B N) hn hs hQ hP hl
  exact he

end Juntas.Trade
