import Juntas.FiniteDecoder
import Juntas.TwentyFive

/-! Coupling of the algorithms as the dimensions vary. The public
preparation is allowed to depend on the dimension and the fixed codec,
but not on the learner's example tape, input matrix, right-hand side
or secret. At small or invalid parameters both functions return
trivial answers. -/
noncomputable section
open Filter
open scoped Classical Topology
namespace Juntas.Decoding

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Module F2 K]

def InRange (u k m : ℕ) := 512 ≤ u ∧ 32 ≤ k ∧ k ≤ 8*u ∧ 0 < m ∧ m ≤ challengeCap u
abbrev RowInput (u : ℕ) := LpnDecision (dimension u)

variable {u k m : ℕ}

theorem InRange.pos (h : InRange u k m) : Nonempty (Fin k) :=
  ⟨⟨0,by have := h.2.1; omega⟩⟩

theorem InRange.fit (h : InRange u k m) : k ≤ population u :=
  h.2.2.1.trans (population_size _)

theorem InRange.legal (h : InRange u k m) : Nonempty (Weight (Fin (population u)) k) :=
  weight_inhabited (by rw [Fintype.card_fin]; exact h.fit)

theorem InRange.count (h : InRange u k m) : NeZero ((population u).choose k) :=
  ⟨Nat.choose_ne_zero h.fit⟩

theorem InRange.reads (h : InRange u k m) : NeZero m := ⟨h.2.2.2.1.ne'⟩

def Recovers (c : Codec K) (u k : ℕ) (P : Search K u k) :=
  ∃ (hk : 32 ≤ k) (_he : Nonempty (Weight (Fin (population u)) k)),
    1/2 < averageRecovery c hk P

def Reduction (c : Codec K) (A : PACMachine (bitLength u) m) (k : ℕ)
    (F : RowInput u) (P : Search K u k) : Prop :=
  ∀ h : InRange u k m,
    letI := h.pos
    letI := h.count
    letI := h.reads
    ∃ V : Hardware c u k,
    F = V.decision A.ν A.eval A.train (probes u k) ∧
    P = V.algorithm A.ν A.eval A.train (probes u k)

theorem Reduction.correct {c : Codec K} {A : PACMachine (bitLength u) m}
    {F : RowInput u} {P : Search K u k} (hp : Reduction c A k F P) (h : InRange u k m)
    (ha : A.good (juntaSize k) (1/2^(juntaSize k+4))) :
    (∀ R, Test (F R)) ∧ (Recovers c u k P ∨ 1/(40*m) ≤ |Hardware.score u F|) := by
  letI := h.pos
  letI := h.legal
  letI := h.count
  letI := h.reads
  obtain ⟨V,rfl,rfl⟩ := hp h
  obtain ⟨hv,hh⟩ := V.finite_21 A.ν A.eval A.train h.1 h.2.1 h.2.2.1 h.2.2.2.2 ha (probe_cap u k)
  exact ⟨hv,hh.imp_left fun hx => ⟨h.2.1,h.legal,hx⟩⟩

theorem reduction_exists (c : Codec K) (A : PACMachine (bitLength u) m) (k : ℕ) :
    ∃ F P, Reduction c A k F P := by
  by_cases h : InRange u k m
  · letI := h.pos
    letI := h.count
    letI := h.reads
    obtain ⟨V⟩ := hardware_exists c h.1 h.2.2.1
    exact ⟨V.decision A.ν A.eval A.train (probes u k),V.algorithm A.ν A.eval A.train (probes u k),
      fun _ => ⟨V,rfl,rfl⟩⟩
  exact ⟨fun _ _ => 0,fun _ _ => Law.point none,fun h' => (h h').elim⟩

variable {j M : ℕ → ℕ}
abbrev Learners (M : ℕ → ℕ) := ∀ u, PACMachine (bitLength u) (M u)
abbrev SearchFamily (K : Type) [Field K] [Fintype K] [DecidableEq K] (j : ℕ → ℕ) :=
  ∀ u, Search K u (j u)

def Coupled (c : Codec K) (A : Learners M) (j : ℕ → ℕ)
    (F : ∀ u, RowInput u) (P : SearchFamily K j) :=
  ∀ᶠ u in atTop, Reduction c (A u) (j u) (F u) (P u)

theorem coupled_exists (c : Codec K) (A : Learners M) (j : ℕ → ℕ) :
    ∃ F P, Coupled c A j F P := by
  choose F P h using fun u => reduction_exists c (A u) (j u)
  exact ⟨F,P,Eventually.of_forall h⟩

end Juntas.Decoding
