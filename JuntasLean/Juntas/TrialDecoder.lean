import Juntas.PublicDecoder
import Juntas.PositionRecovery
import Juntas.Repeat
import Juntas.Bridge

/-! A single public attempt. A guess of H specifies all the tables.
A correct branch is evaluated on independent padded examples. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.Decoding

variable {K N L J D α κ X Ω : Type} [Field K] [Module F2 K] [Fintype K] [DecidableEq K]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  [Fintype N] [DecidableEq N] [Fintype D] [DecidableEq D]
  [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  [Fintype X] [Fintype Ω] {m t : ℕ}
  {η : ℝ} {h₀ : 0 ≤ η} {h₁ : η ≤ 1}
  (c : Codec K) (w : Wire N L κ α) (ν : Law Ω)
  (eval : X → Cube α → Ω → Bool) (A : Learner (Cube α) X m)

def relevantCount (J L : Type) [Fintype J] [Fintype L] :=
  512*(Fintype.card J + Fintype.card L)

def solver (J : Type) [Fintype J] (t : ℕ) (P : N → D → K) (B : L → D → K)
    (z : Fin m → Example (Input K N L)) : Law (Option (N → L → K)) :=
  (Law.piLaw (fun i => padExample (pack c w) (z i))).bind
    (recoverRows w ν eval A t (relevantCount J L) (Fintype.card J) P B)

def scoreBranch (J : Type) [Fintype J] (t : ℕ) (Z : N → L → K)
    (P : N → D → K) (z : Fin m → Example (Input K N L)) :=
  (solver c w ν eval A J t P (syndromeMatrix P Z) z).w (some Z)

omit [Module F2 K] [DecidableEq J] [Fintype D] [DecidableEq D] in
theorem score_valid (Z : N → L → K) (P : N → D → K) :
    Test (scoreBranch c w ν eval A J t Z P) :=
  fun _ => ⟨Law.nonneg _ _,Law.w_le_one _ _⟩

def LearnsPrecise (r : ℕ) :=
  ∀ f : Cube α → Bool, IsJunta f r → 2/3 ≤ success ν eval A (labeled f) (1/2^(r+4))

def ProbeCap (n r t : ℕ) := 0 < t ∧ log (200*n) ≤ (t:ℝ) / 2^(2*r+3)

omit [Module F2 K] [Fintype D] [DecidableEq D] in
theorem clean_score (Z : N → L → K) (H : J → L → K) (P : N → D → K)
    (hs : Separated c (systematic H)) (hz : (active Z).card = Fintype.card J)
    (hp : NoRelation K P (2*Fintype.card J))
    (hl : LearnsPrecise ν eval A (relevantCount J L))
    (ht : ProbeCap (Fintype.card α) (relevantCount J L) t) :
    66/100 ≤ ((labeled (detected c Z (systematic H))).iid m).mean
      (scoreBranch c w ν eval A J t Z P) := by
  let f := predicate c w Z (systematic H)
  have hj : IsJunta f (relevantCount J L) := by
    simpa [relevantCount,hz,f] using target_junta c w Z (systematic H)
  have hh := ideal_correct c w ν eval A hs hp hz rfl (hl _ hj) ht.1 ht.2
  have he := post_mean (labeled (detected c Z (systematic H))) (padExample (pack c w))
    (branchScore w ν eval A t (relevantCount J L) (Fintype.card J) P Z)
  rw [pad_labeled _ (pack_target c w Z (systematic H))] at he
  exact hh.trans_eq he.symm

def TableBook (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (c : Codec K) (J L : Type)
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] :=
  ∀ H : J → L → K, Separated c (systematic H) → Scheme h₀ h₁ c H

omit [Module F2 K] in
theorem book_exists (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hη : 512*η ≤ 1)
    (hc : columnCost (Fintype.card J + Fintype.card L) (Fintype.card K) η < 1/2) :
    Nonempty (TableBook h₀ h₁ c J L) :=
  ⟨fun H h => Classical.choice (scheme_exists h₀ h₁ c H h hη hc)⟩

variable {c} (S : TableBook h₀ h₁ c J L)

def attempt (t : ℕ) (P : N → D → K) (B : L → D → K) (χ : N → J)
    (H : J → L → K) : Law (Option (N → L → K)) :=
  if hs : Separated c (systematic H) then
    (((S H hs).publicRows χ P B).iid m).bind (solver c w ν eval A J t P B)
  else Law.point none

theorem attempt_value (t : ℕ) (P : N → D → K) (χ : N → J) (Z : N → L → K)
    (H : J → L → K) (hs : Separated c (systematic H)) :
    (attempt w ν eval A S t P (syndromeMatrix P Z) χ H).w (some Z) =
      (((S H hs).publicRows χ P (syndromeMatrix P Z)).iid m).mean
        (scoreBranch c w ν eval A J t Z P) := by
  rw [attempt,dif_pos hs]
  rfl

end Juntas.Decoding
