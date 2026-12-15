import Juntas.PriceBounds
import Juntas.OrderedSupport

/-! The explicit decoder and LPN alternative of Theorems 9 and 21
at the dimensions in the paper. The good hidden ordering is *not* a
parameter of the decoder. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.Decoding

def bitLength (u : ℕ) := 2*512*population u
def padLength (u k : ℕ) := 512 * (population u-k/2)
def juntaSize (k : ℕ) := 512*(k+k/2)

theorem wiring {u k : ℕ} (hk : k ≤ 8*u) :
    Nonempty (Wire (Fin (population u)) (Fin (k/2))
      (Fin (padLength u k)) (Fin (bitLength u))) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  unfold bitLength padLength
  have := population_size u
  omega

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {u k : ℕ}

def legalRows (K : Type) [Field K] [Fintype K] [DecidableEq K] (k : ℕ) :=
  (Law.uniform (Fin k → Fin (k/2) → K)).prob NonzeroRows

theorem legal_positive (c : Codec K) (hk : 32 ≤ k) : 0 < legalRows K k := by
  have he := rows_positive (J := Fin k) (L := Fin (k/2)) c
  rw [Fintype.card_fin,Fintype.card_fin] at he
  exact lt_of_lt_of_le (by linarith [tiny_empty hk]) he

def values (c : Codec K) {k : ℕ} (hk : 32 ≤ k) :=
  (Law.uniform _).condition NonzeroRows (legal_positive c hk)

theorem values_separated (c : Codec K) (hk : 32 ≤ k) :
    (values c hk).prob (fun H => ¬Separated c (systematic H)) ≤ 1/100 := by
  have he := separation_conditioned c (legal_positive c hk)
    (by simp only [Fintype.card_fin]; linarith [tiny_empty hk])
  rw [Fintype.card_fin,Fintype.card_fin] at he
  exact he.trans (tiny_sep hk)

variable [Module F2 K] {Ω X : Type} [Fintype Ω] [Fintype X] {m t : ℕ}

abbrev Search (K : Type) [Field K] [Fintype K] [DecidableEq K] (u k : ℕ) :=
  (Fin (population u) → Fin (height u k) → K) →
  (Fin (k/2) → Fin (height u k) → K) →
  Law (Option (Fin (population u) → Fin (k/2) → K))

def averageRecovery [Nonempty (Weight (Fin (population u)) k)] (c : Codec K) (hk : 32 ≤ k) (algorithm : Search K u k) :=
  (supportLaw (Fin (population u)) k).mean fun e =>
    (values c hk).mean fun H =>
      (Law.uniform (Fin (population u) → Fin (height u k) → K)).mean fun P =>
        (algorithm P (syndromeMatrix P (place e H))).w (some (place e H))

abbrev Book (c : Codec K) (u k : ℕ) :=
  TableBook (rate_positive u).le (rate_bound u) c (Fin k) (Fin (k/2))

omit [Module F2 K] in
theorem available_book (c : Codec K) (hu : 512 ≤ u) (hk : k ≤ 8*u) :
    Nonempty (Book c u k) := by
  apply book_exists
  · linarith [rate_tiny hu,rate_positive u]
  rw [Fintype.card_fin,Fintype.card_fin,c.cardinal]
  exact column_small hu hk

def noticeable (u m : ℕ) :=
  ∃ F : LpnDecision (dimension u), (∀ A, Test (F A)) ∧
    (1:ℝ)/(40*m) ≤ |lpnGap (binaryNoise (rate u) (rate_positive u).le (rate_bound u) _) F|

set_option exponentiation.threshold 1024 in
theorem decoding_21 [Nonempty (Fin k)] [Nonempty (Weight (Fin (population u)) k)] (c : Codec K) (hu : 512 ≤ u) (hk : 32 ≤ k) (hk' : k ≤ 8*u)
    (w : Wire (Fin (population u)) (Fin (k/2)) (Fin (padLength u k)) (Fin (bitLength u)))
    (ν : Law Ω) (eval : X → Cube (Fin (bitLength u)) → Ω → Bool)
    (A : Learner (Cube (Fin (bitLength u))) X m) (S : Book c u k)
    (hm : 0 < m) (hl : LearnsPrecise ν eval A (juntaSize k))
    (ht : ProbeCap (bitLength u) (juntaSize k) t) :
    1/2 < averageRecovery c hk (decoder w ν eval A S t : Search K u k) ∨ noticeable u m := by
  have hη : rate u < 1/2 := by linarith [rate_tiny hu,rate_positive u]
  have hn : ∀ H, 0 < (values c hk).w H → NonzeroRows H :=
    fun _ h => Law.cond_pos (P := NonzeroRows) h
  have hr : relevantCount (Fin k) (Fin (k/2)) = juntaSize k := by simp [relevantCount,juntaSize]
  refine decoding_alternative w ν eval A S hη (supportLaw (Fin (population u)) k)
    (values c hk) hn (D := Fin (height u k)) (d := dimension u) ?_ ?_ hm ?_ ?_
    (values_separated c hk) ?_ (rank_small (dimension_big (by omega))) ?_
  · rw [Fintype.card_fin,Fintype.card_fin,height]
  · rw [Fintype.card_fin,Fintype.card_fin]
    exact space_for_lpn (u := u) (by omega) k
  · rw [hr]; exact hl
  · rw [Fintype.card_fin,hr]; exact ht
  · rw [Fintype.card_fin]
    exact column_risk c (by omega : 16 ≤ u) hk' (Fintype.card_fin _) (Fintype.card_fin _)
  rw [Fintype.card_fin,Fintype.card_fin]
  exact signed_price_small hu (Nat.sub_le _ _)

end Juntas.Decoding
