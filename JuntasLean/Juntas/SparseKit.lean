import Juntas.BinaryTest
import Juntas.SparseExperiment
import Juntas.PrecisePAC
import Juntas.ClassesPAC

/-! Sample-level algorithms and advantages for both lower bounds.
A single center table and a single layout work for every weight-k
support. Rejection for the center sampler has a finite worst-case cap. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Trade

variable {N r m q v J : ℕ} {s : ℝ}

abbrev SparseTest (N J : ℕ) := Input N J → ℝ

def Breaks (N k J : ℕ) (D : SparseTest N J) :=
  Test D ∧ ∃ h : Nonempty (Weight (Fin N) k), 1/3 < @advantage N J k h D

abbrev Setup (N r : ℕ) (s : ℝ) :=
  BinaryBook (Fin (blocks r s)) (Fin N) (noise_nonneg N) (noise_le N) (precision N) ×
    Layout (Fin (blocks r s)) (Fin N) (Fin (N^2-blocks r s*(N+1))) (Fin (N^2))

theorem setup_exists (h : Fits N r s) : Nonempty (Setup N r s) := by
  obtain ⟨e⟩ := h.familyLayout
  have ho : oddSize (Fin (blocks r s)) := by simpa [oddSize] using odd r s
  obtain ⟨W⟩ := binary_book (h₀ := noise_nonneg N) (h₁ := noise_le N)
    (J := Fin N) ho (d := precision N) rfl (by simpa [noise] using binary_diagonal h.noise_ok.2)
  exact ⟨W,e⟩

structure QueryMachine (n m q : ℕ) where
  X : Type
  Ω : Type
  R : Type
  [out : Fintype X]
  [coins : Fintype Ω]
  [seeds : Fintype R]
  ν : Law Ω
  ρ : Law R
  eval : X → Cube (Fin n) → Ω → Bool
  run : (Fin m → Example (Cube (Fin n))) → R → Plan (Fin n) X q

attribute [instance] QueryMachine.out QueryMachine.coins QueryMachine.seeds
abbrev PassiveMachine (n m : ℕ) := Decoding.PACMachine n m

variable {n : ℕ}
def QueryMachine.good (A : QueryMachine n m q) (P : PAC.Concept n) :=
  ∀ f, P f → 2/3 ≤ hybridSuccess A.eval A.ν A.ρ A.run (labeled f) f

def passiveGood (A : PassiveMachine n m) (P : PAC.Concept n) :=
  ∀ f, P f → 2/3 ≤ success A.ν A.eval A.train (labeled f) (1/4)

def QueryMachine.simulate (A : QueryMachine n m q) : PassiveMachine n (m+checkCount q) :=
  { H := A.X, Ω := A.Ω, ν := A.ν, eval := A.eval, train := removeMQ A.eval A.ν A.ρ A.run }

namespace Setup
variable (V : Setup N r s) (A : PassiveMachine (N^2) m)

def detect (v : ℕ) : SparseTest N ((m+v)*blocks r s) :=
  V.1.run V.2 A.ν A.eval A.train v

theorem average (h : Fits N r s)
    (hl : (m+v : ℕ)*binaryLoss (blocks r s) (noise N) ≤ (1:ℝ)/12)
    {δ : ℝ} (hv : 400 ≤ v) (hd : 0 < δ) (hvδ : 6 ≤ (v:ℝ)*δ^2)
    (hs : ∀ F : Family (Fin (N^2)), EqualBlocks F r →
      2/3-1/100 ≤ success A.ν A.eval A.train (labeled (threshold F)) (3/8-δ)) :
    Breaks N (weight r s) ((m+v)*blocks r s) (V.detect A v) := by
  letI hi : Nonempty (Weight (Fin N) (weight r s)) := weight_inhabited
    (by rw [Fintype.card_fin]; exact h.secret_size.trans (Nat.log_le_self _ _))
  refine ⟨V.1.valid _ _ _ _ _,hi,?_⟩
  unfold advantage uniformSparse
  rw [Law.mean_bind,Law.mean_uniform,lt_sub_iff_add_lt]
  conv_lhs => rw [← avg_const (α := Weight (Fin N) (weight r s)) (1/3 + _)]
  unfold avg
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro S _
  exact lt_sub_iff_add_lt.mp (V.1.fixed_advantage V.2 A.ν A.eval A.train (odd r s)
    h.sparse.2.1 hl hv hd hvδ hs S.val (mem_powersetCard.mp S.property).2)

variable {P : PAC.Concept (N^2)}

theorem passive (h : Fits N r s) (hm : AdmissibleSamples N r s m)
    (hp : PAC.disjoint (N^2) r ≤ P) (hs : passiveGood A P) :
    Breaks N (weight r s) ((m+400)*blocks r s) (V.detect A 400) := by
  apply V.average A h (h.loss (q := 0) hm (by omega) (by omega))
    (δ := 1/8) (by decide) (by norm_num) (by norm_num)
  intro F hF
  rw [show (3:ℝ)/8-1/8=1/4 by norm_num]
  exact (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1/100)).trans (hs _ (hp _ ⟨F,hF,rfl⟩))

theorem query (B : QueryMachine (N^2) m q) (h : Fits N r s)
    (hm : AdmissibleSamples N r s m) (hq : q ≤ N^2)
    (hp : PAC.disjoint (N^2) r ≤ P) (hs : B.good P) :
    Breaks N (weight r s) ((m+checkCount q+2000)*blocks r s) (V.detect B.simulate 2000) := by
  apply V.average B.simulate h (h.loss hm le_rfl hq)
    (δ := 1/16) (by decide) (by norm_num) (by norm_num)
  intro F hF
  rw [show (3:ℝ)/8-1/16=5/16 by norm_num]
  exact removeMQ_success B.eval B.ν B.ρ B.run _ _ (hs _ (hp _ ⟨F,hF,rfl⟩))

end Setup
end Juntas.Trade
