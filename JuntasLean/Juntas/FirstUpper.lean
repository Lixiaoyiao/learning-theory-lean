import Juntas.ReadQueries
import Juntas.FixedMoment

/-! The cheap-query regime of Theorem 26: once B has been read,
unrestricted postprocessing can search exhaustively for Z. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas.Decoding
variable {N K L D : Type} [Fintype N] [LinearOrder N] [Field K] [Fintype K]
    [DecidableEq K] [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
    {g t k : ℕ}

def brute (A : N → D → K) (k : ℕ) (B : L → D → K) :=
  if h : ∃ Z : N → L → K, Checks A B k Z then active h.choose else ∅

omit [Fintype D] [DecidableEq D] in
theorem brute_exact {A : N → D → K} (ha : NoRelation K A (2*k))
    {H : Fin k → L → K} (hh : NonzeroRows H) (S : Weight N k) :
    brute A k (planted H A S) = S.val := by
  let Z := place (ordered S) H
  have he : active Z = S.val := ordered_active S H hh
  have hc : (active Z).card = k := by rw [he,weight_card]
  have hz : ∃ W, Checks A (planted H A S) k W := ⟨Z,hc,rfl⟩
  have he' : hz.choose = Z := unique_sparse ha hz.choose_spec.1.le hc.le hz.choose_spec.2
  rw [brute,dif_pos hz,he',he]

def readRisk (q n d k : ℕ) := (relationCount n q (2*k):ℝ)/q^d

theorem read_upper (hg : 0 < g) (hl : g ≤ Fintype.card D * Fintype.card L)
    (ht : Fintype.card D * Fintype.card L ≤ t*g) (k : ℕ) :
    (∀ A : N → D → K, Queries K g (t*Fintype.card K^g)
      (brute (L := L) A k)) ∧
    (Law.uniform (N → D → K)).prob (fun A => ∃ H : Fin k → L → K, NonzeroRows H ∧
      ∃ S : Weight N k, brute A k (planted H A S) ≠ S.val) ≤
        readRisk (Fintype.card K) (Fintype.card N) (Fintype.card D) k := by
  have hr : finrank K (L → D → K) = Fintype.card D * Fintype.card L := by
    rw [finrank_pi_fintype]
    simp [mul_comm]
  refine ⟨fun _ => read_complete _ hg (by rw [hr]; exact hl) (by rw [hr]; exact ht),?_⟩
  refine le_trans (Law.prob_mono _ ?_) ((random_independence (K := K) (2*k)).trans ?_)
  · rintro A ⟨H,hh,S,hs⟩ ha
    exact hs (brute_exact ha hh S)
  rw [readRisk,Fintype.card_fun,Nat.cast_pow]

end Juntas.Decoding
