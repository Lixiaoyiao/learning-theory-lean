import Juntas.Coupled
import Juntas.Realizations

/-! Quantifiers of the computational transfer. P is needed only for
the single time exponent and gap exponent 1 after a sufficiently
large dimension. I is stated for individual uniform search programs.
The two explicit cost premises concern only implementation of the
given constructions, and say nothing about success or hardness. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding
open Resource
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Module F2 K]
    {c : Codec K} {k T M : ℕ → ℕ}

abbrev BinaryModel := Model RowInput
abbrev DecoderModel (K : Type) [Field K] [Fintype K] [DecidableEq K] (k : ℕ → ℕ) :=
  Model (fun u => Search K u (k u))

def P (C : BinaryModel) :=
  ∀ F, C.Within F challengeCap → (∀ᶠ u in atTop, ∀ R, Test (F u R)) →
    ∀ᶠ u in atTop, |Hardware.score u (F u)| < 1/(challengeCap u:ℝ)

def Solves (c : Codec K) (k : ℕ → ℕ) (D : SearchFamily K k) :=
  ∀ᶠ u in atTop, Recovers c u (k u) (D u)

def I (c : Codec K) (k : ℕ → ℕ) (C : DecoderModel K k) (γ : ℝ) :=
  ∀ D B, C.runs D B → (∀ᶠ u in atTop, (B u : ℝ) ≤ budget u (k u) γ) →
    ¬ Solves c k D

def I_sublinear (c : Codec K) (k : ℕ → ℕ) (C : DecoderModel K k) :=
  ∀ D B, C.runs D B → AtRate k 0 (fun u => (B u:ℝ)) → ¬ Solves c k D

def GoodFamily (k : ℕ → ℕ) (A : Learners M) :=
  ∀ᶠ u in atTop, (A u).good (juntaSize (k u)) (accuracy k u)

def payload (k T M : ℕ → ℕ) (u : ℕ) := branchData u (k u) (T u) (M u)
def workFactor (k : ℕ → ℕ) (u : ℕ) := branches (k u)

structure Execution (C : BinaryModel) (G : DecoderModel K k) (c : Codec K)
    (A : Learners M) (T : ℕ → ℕ) where
  binary : ∀ u, RowInput u
  search : SearchFamily K k
  construction : Coupled c A k binary search
  binary_cost : C.PolynomialIn binary (payload k T M)
  search_cost : G.Repeated search (workFactor k) (payload k T M)

variable {A : Learners M} {C : BinaryModel} {G : DecoderModel K k} (V : Execution C G c A T)

theorem from_p (hP : P C) (h : Regime k) (ha : GoodFamily k A)
    (hm : ∀ᶠ u in atTop, 0 < M u ∧ M u ≤ T u)
    (ht : AtRate k 0 (fun u => (T u:ℝ))) :
    Solves c k V.search := by
  obtain ⟨_,hM,hB⟩ := learner_envelope h (hm.mono fun _ hh => hh.2) ht
  have hr : ∀ᶠ u in atTop, InRange u (k u) (M u) := by
    filter_upwards [eventually_ge_atTop 512,h.grows.eventually (eventually_ge_atTop 32),
      h.fits,hm,hM] with u hu hk hh he hf
    exact ⟨hu,hk,hh,he.1,by omega⟩
  have hi := (V.construction.and (hr.and ha)).mono fun u hu =>
    hu.1.correct hu.2.1 hu.2.2
  have hs := hP V.binary (V.binary_cost.cap hB) (hi.mono fun _ h => h.1)
  filter_upwards [hi,hs,hM,hm] with u hu he h₁ h₂
  rcases hu.2 with hp|hg
  · exact hp
  have hj : (0:ℝ) < M u := by exact_mod_cast h₂.1
  have hh : (40:ℝ)*M u ≤ challengeCap u := by exact_mod_cast h₁
  exact (not_lt_of_ge ((one_div_le_one_div_of_le (by positivity) hh).trans hg) he).elim

theorem search_bound (h : Regime k)
    (hm : ∀ᶠ u in atTop, M u ≤ T u)
    (ht : AtRate k 0 (fun u => (T u:ℝ))) {a : ℝ}
    (hg : AtRate k a (fun u => (guesses (k u):ℝ))) :
    ∃ B, G.runs V.search B ∧ AtRate k a (fun u => (B u:ℝ)) := by
  obtain ⟨p,B,hb,hh⟩ := V.search_cost
  have hf := decoder_time h hg ht (learner_envelope h hm ht).1 p
  exact ⟨B,hb,hf.le (Eventually.of_forall (fun _ => by positivity)) (hh.mono
    fun _ hu => by exact_mod_cast hu)⟩

theorem conditional_21 (hP : P C) (h : Regime k) (ha : GoodFamily k A)
    (hm : ∀ᶠ u in atTop, 0 < M u ∧ M u ≤ T u)
    (ht : AtRate k 0 (fun u => (T u:ℝ))) :
    Solves c k V.search ∧ ∃ B, G.runs V.search B ∧
      ∃ tail : ℕ → ℕ, AtRate k 0 (fun u => (tail u:ℝ)) ∧
        ∀ᶠ u in atTop, B u ≤ guesses (k u)*tail u := by
  obtain ⟨p,B,hb,hh⟩ := V.search_cost
  have hx := (learner_envelope h (hm.mono fun _ hu => hu.2) ht).1
  refine ⟨from_p V hP h ha hm ht,B,hb,fun u => colorTries (k u)*(payload k T M u)^p,?_,?_⟩
  · simp only [Nat.cast_mul]
    exact h.color_rate.mul_zero (h.branch_rate ht hx p)
  exact hh.mono fun u hu => by simpa only [workFactor,branches,mul_assoc] using hu

end Juntas.Decoding
