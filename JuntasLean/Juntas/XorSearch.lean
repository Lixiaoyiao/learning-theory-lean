import Juntas.XorGap
import Juntas.XorLocate
import Juntas.MixGap

/-! Planted XOR search from a per-secret test. No search-to-decision
hypothesis is needed. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.XOR
open Decoding

variable {N D : Type} [Fintype N] [LinearOrder N] [DecidableEq D] [Fintype D]
    {p η : ℝ} {b m k t d : ℕ} (h : Valid p η k)
    {T : (Fin m → Fin b → Example (Cube N)) → ℝ} (htest : Test T)

def search (h : Valid p η k) (t : ℕ) (htest : Test T) (A : N → Bin D) (v : Bin D) :=
  ((publicRows h A v).iid (t*(m*b))).bind (locate t htest)

abbrev Algorithm (N D : Type) [DecidableEq N] [Fintype N] :=
  (N → Bin D) → Bin D → Law (Finset N)

def successAt (alg : Algorithm N D) (S : Weight N k) :=
  avg fun A => (alg A (plantedSum A S.val)).w S.val

def recovery (k : ℕ) [Nonempty (Weight N k)] (alg : Algorithm N D) :=
  (Law.uniform (Weight N k)).mean (successAt alg)

def MatchGap (h : Valid p η k) (T : (Fin m → Fin b → Example (Cube N)) → ℝ) :=
  ∀ S : Finset N, S.card = k → 1/3 <
    (foldTape (sparseRow h.target_pos h.target_le S) b m).mean T -
      (foldTape (nullRows N) b m).mean T

theorem fixed_search (hT : MatchGap h T) (S : Weight N k)
    (hd : Fintype.card D = d+k) (ho : Fintype.card N-k ≤ d^2)
    (hm : 0 < m) (hb : 0 < b) (ht : 0 < t) :
    ∃ F : LpnDecision d, (∀ A, Test (F A)) ∧
      1-failRate (Fintype.card N) t-1/(2:ℝ)^d +
        lpnGap (binaryNoise p h.nonneg (by linarith [h.small]) _) F * (t*(m*b):ℕ) ≤
      successAt (D := D) (search h t htest) S := by
  let g := fun x => (locate t htest x).w S.val
  have hg : Test g := fun x => ⟨(locate t htest x).nonneg _,Law.w_le_one _ _⟩
  obtain ⟨F,hF,he⟩ := gap_transfer (ordered S) h D (Fintype.card_fin _) hd
    (by rw [Fintype.card_fin]; exact ho) (by positivity) g hg
  refine ⟨F,hF,?_⟩
  rw [ordered_location,rowGap] at he
  rw [avg_sub,avg_const] at he
  have hi := locate_success htest h.target_pos h.target_le ht
    (hT S.val (weight_card S))
  rw [Law.prob_point] at hi
  have read (μ : Law (Example (Cube N))) :
      ((μ.iid (t*(m*b))).bind (locate t htest)).w S.val =
        (μ.iid (t*(m*b))).mean g := rfl
  rw [read] at hi
  unfold successAt search
  simp only [read]
  linarith only [(abs_le.mp he).1,hi]

theorem average_search [Nonempty (Weight N k)] (hT : MatchGap h T)
    (hd : Fintype.card D = d+k) (ho : Fintype.card N-k ≤ d^2)
    (hm : 0 < m) (hb : 0 < b) (ht : 0 < t) :
    ∃ F : LpnDecision d, (∀ A, Test (F A)) ∧
      1-failRate (Fintype.card N) t-1/(2:ℝ)^d +
        lpnGap (binaryNoise p h.nonneg (by linarith [h.small]) _) F * (t*(m*b):ℕ) ≤
      recovery (D := D) k (search h t htest) := by
  exact mix_constant_gap _ _ _ (fun S _ => fixed_search h htest hT S hd ho hm hb ht)

end Juntas.XOR
