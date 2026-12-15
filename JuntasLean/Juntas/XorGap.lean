import Juntas.XorPublic
import Juntas.ViewGap

/-! The actual and ideal success probabilities differ by M times
an ordinary LPN gap plus at most the rank failure probability. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas.XOR
open Decoding

variable {N J O : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] (e : Arrangement J O N)
    {p η : ℝ} {k M d : ℕ} (h : Valid p η k)
    (D : Type) [Fintype D] [DecidableEq D]

def rowGap (h : Valid p η k) (D : Type) [Fintype D] [DecidableEq D]
    (S : Finset N) (g : (Fin M → Example (Cube N)) → ℝ) :=
  avg fun A : N → Bin D =>
    ((publicRows h A (plantedSum A S)).iid M).mean g -
      ((sparseRow h.target_pos h.target_le S).iid M).mean g

theorem row_gap_eq (hk : Fintype.card J = k)
    (g : (Fin M → Example (Cube N)) → ℝ) :
    rowGap h D (location e) g =
      selectedGap (bitsError J h) (identity (O := O)) (observe e)
        (binaryNoise p h.nonneg (by linarith [h.small]) O)
        (fun (_ : Bin D →ₗ[F2] Bin J) _ => g) := by
  let F := fun z : (Bin D →ₗ[F2] Bin J) × (Bin D →ₗ[F2] Bin O) =>
    ((realRows (bitsError J h) (identity (O := O)) (observe e)
        (binaryNoise p h.nonneg (by linarith [h.small]) O) z.1 z.2).iid M).mean g -
      ((idealRows (bitsError J h) (observe e)).iid M).mean g
  refine Eq.trans (b := avg F) ?_ (avg_prod F)
  apply avg_equiv (binSplit e D F2)
  intro A
  unfold F
  rw [ideal_row e h hk,public_law]
  rfl

theorem gap_transfer (hk : Fintype.card J = k) (hd : Fintype.card D = d+k)
    (ho : Fintype.card O ≤ d^2) (hm : 0 < M)
    (g : (Fin M → Example (Cube N)) → ℝ) (hg : Test g) :
    ∃ F : LpnDecision d, (∀ A, Test (F A)) ∧
      |rowGap h D (location e) g -
        lpnGap (binaryNoise p h.nonneg (by linarith [h.small]) _) F * M| ≤ 1/(2:ℝ)^d := by
  let μ := binaryNoise p h.nonneg (by linarith [h.small]) O
  have hr : finrank F2 (Bin D) = finrank F2 (Bin J) + finrank F2 (Bin (Fin d)) := by
    simp [Bin,hd,hk,add_comm]
  obtain ⟨A,hA,he⟩ := row_replacement (unsigned μ) (bitsError J h)
    (identity (O := O)) (observe e) (Bin (Fin d)) hr
    (g := fun _ _ => g) (fun _ _ => hg) hm
  let ee : Arrangement O (Fin (d^2-Fintype.card O)) (Fin (d^2)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega)
  let P := takeBits ee
  refine ⟨fun B z => A (P.comp B) (P z),fun _ _ => hA _ _,?_⟩
  rw [project_lpn P (take_all ee),take_error,row_gap_eq e h _ hk]
  rw [no_price,mul_one] at he
  simpa only [Bin,finrank_pi,Fintype.card_fin] using he

end Juntas.XOR
