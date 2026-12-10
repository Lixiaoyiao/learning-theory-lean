import LeanPapers.DirectSums.ListPACCharacterization
import Mathlib.Data.Nat.Cast.Order.Ring

/-! A counting bound for pseudocubes using one recorded label. -/

namespace LeanPapers.DirectSums

open scoped BigOperators

theorem DS.Cube.two_pow_le_card {Y : Type} {n : ℕ} {W : Finset (Fin n → Y)}
    (h : DS.Cube 1 W) : 2^n ≤ W.card := by
  classical
  induction n with
  | zero => simpa using Finset.card_pos.mpr h.nonempty
  | succ n ih =>
    letI : DecidableEq (Fin n → Y) := Classical.decEq _
    let project (r : Fin (n+1) → Y) (i : Fin n) := r i.succ
    let W' := W.image project
    have hW' : DS.Cube 1 W' := h.project ⟨Fin.succ,Fin.succ_injective _⟩
    have hSmall := ih hW'
    have hFiber (v : Fin n → Y) (hv : v ∈ W') :
        2 ≤ (W.filter (fun r => project r = v)).card := by
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨e,hinj,he⟩ := h.fiber r hr 0
      let into (i : Fin 2) : ↑(W.filter (fun u => project u = project r)) :=
        ⟨e i,Finset.mem_filter.mpr ⟨(he i).1,
          funext (fun j => (he i).2 j.succ (Fin.succ_ne_zero _))⟩⟩
      have hi : Function.Injective into := fun i j heq => hinj (congrArg Subtype.val heq)
      simpa using Fintype.card_le_of_injective into hi
    calc
      2^(n+1) = 2 * 2^n := by rw [pow_succ,mul_comm]
      _ ≤ 2 * W'.card := Nat.mul_le_mul_left _ hSmall
      _ = ∑ _v ∈ W', 2 := by rw [Finset.sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ v ∈ W', (W.filter (fun r => project r = v)).card :=
        Finset.sum_le_sum hFiber
      _ = W.card := (Finset.card_eq_sum_card_image project W).symm

namespace Lists

theorem one_record_rules_out_cube {X : Type} {a n : ℕ} {F : PartialClass X (Fin a)}
    (predict : X × Fin a → X → Fin a) (hn : n*a < 2^n)
    (hpred : ∀ (x : Fin n ↪ X) (w : Fin n → Fin a),
      (∃ f ∈ F, ∀ i, f (x i) = some (w i)) →
      ∃ q, ∀ i, predict (x q,w q) (x i) = w i) : ¬HasDefinedCube F 1 n := by
  classical
  rintro ⟨x,W,hW,hrep⟩
  have hp (r : ↑W) : ∃ q : Fin n, ∀ i, predict (x q,r.val q) (x i) = r.val i :=
    hpred x r.val (hrep _ r.property)
  choose q hq using hp
  let code (r : ↑W) : Fin n × Fin a := (q r,r.val (q r))
  have hinj : Function.Injective code := by
    intro r s heq
    apply Subtype.ext
    funext i
    have hcode : (x (q r),r.val (q r)) = (x (q s),s.val (q s)) :=
      congrArg (fun p : Fin n × Fin a => (x p.1,p.2)) heq
    rw [← hq r i,hcode,hq s i]
  have hCard : W.card ≤ n*a := by simpa using Fintype.card_le_of_injective code hinj
  exact (not_le_of_gt hn) (hW.two_pow_le_card.trans hCard)

theorem exists_one_record_cube_threshold (a : ℕ) : ∃ n, 0 < n ∧ n*a < 2^n := by
  refine ⟨2*(a+1),by omega,?_⟩
  apply lt_of_lt_of_le _ (Nat.two_mul_sq_add_one_le_two_pow_two_mul (a+1))
  have hs : a < a+1 := Nat.lt_succ_self _
  have hmul : 2*(a+1)*a < 2*(a+1)*(a+1) := Nat.mul_lt_mul_of_pos_left hs (by omega)
  exact hmul.trans_le (by rw [mul_assoc,← pow_two]; omega)

end Lists
end LeanPapers.DirectSums
