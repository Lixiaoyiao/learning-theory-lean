import Juntas.SparseSecret
import Juntas.Exceptional
import Juntas.UnionTest
import Juntas.PathMap

/-! Uniform stability when replacing the Gaussian draws used by the
one-row distinguisher itself. The challenge row remains untouched. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A] {m : ℕ} {δ ε : ℝ}

omit [Fintype X] in
theorem post_near {K K' : X → Law Y} (he : ∀ x, Close δ (K x) (K' x))
    {g : (Fin m → Y) → ℝ} (hg : Test g) (z : Fin m → X) :
    |postBatch K g z - postBatch K' g z| ≤ m*δ := by
  have hh := Law.pi_close (J := Fin m) (μ := fun i => K (z i)) (ν := fun i => K' (z i))
    (fun i => he _) g hg
  rwa [Fintype.card_fin] at hh

theorem oneRow_near {P P' : Law X} (h : Close δ P P') (hd : 0 ≤ δ)
    (N : Law X) {g g' : (Fin m → X) → ℝ}
    (hg : Test g) (he : ∀ z, |g z-g' z| ≤ ε) (hm : 0 < m) (x : X) :
    |oneRow P N g x - oneRow P' N g' x| ≤ m*δ+ε := by
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rw [oneRow,oneRow,← avg_sub]
  apply mean_bound_abs
  intro i
  let H := fun z : Fin m → X => g (Function.update z i x)
  have hs (j : Fin m) : Close δ (rowStage P N i.val j) (rowStage P' N i.val j) := by
    unfold rowStage
    split
    · exact h
    exact Close.refl _ hd
  have hh := Law.pi_close hs H (fun _ => hg _)
  rw [Fintype.card_fin] at hh
  let ν := Law.piLaw (rowStage (m := m) P' N i.val)
  refine le_trans (abs_sub_le _ (ν.mean H) _) (add_le_add hh ?_)
  exact Law.mean_abs_diff ν fun _ => he _

theorem advantage_near (p : Law A) (P N : A → Law X)
    {D D' : A → X → ℝ} (h : ∀ a x, |D a x-D' a x| ≤ δ) :
    |advantage p P N D - advantage p P N D'| ≤ 2*δ := by
  have hh (R : A → Law X) : |p.mean (fun a => (R a).mean (D a)) -
      p.mean (fun a => (R a).mean (D' a))| ≤ δ :=
    p.mean_abs_diff (fun a => (R a).mean_abs_diff (h a))
  unfold advantage
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (hh P)).1,(abs_le.mp (hh P)).2,
    (abs_le.mp (hh N)).1,(abs_le.mp (hh N)).2]

omit [Fintype X] in
theorem or_near (I : Type) [Fintype I] [DecidableEq I] {p q : I → X → ℝ}
    (hp : ∀ i, Test (p i)) (hq : ∀ i, Test (q i))
    (h : ∀ i x, |p i x-q i x| ≤ δ) (x : X) :
    |orTest p x-orTest q x| ≤ Fintype.card I*δ := by
  have he (S : Finset I) :
      |(∏ i ∈ S, (1-p i x)) - ∏ i ∈ S, (1-q i x)| ≤ S.card*δ := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      let a := ∏ j ∈ S, (1-p j x)
      let b := ∏ j ∈ S, (1-q j x)
      have h₁ : 0 ≤ b := prod_nonneg fun j _ => sub_nonneg.mpr (hq j x).2
      have h₂ : b ≤ 1 := prod_le_one (fun j _ => sub_nonneg.mpr (hq j x).2) (fun j _ => sub_le_self _ (hq j x).1)
      rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul]
      change |(1-p i x)*a - (1-q i x)*b| ≤ _
      refine le_trans (abs_sub_le _ ((1-p i x)*b) _) (add_le_add ?_ ?_)
      · rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hp i x).2)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hp i x).1)).trans ih
      rw [← sub_mul,abs_mul,abs_of_nonneg h₁,sub_sub_sub_cancel_left,abs_sub_comm]
      exact (mul_le_of_le_one_right (abs_nonneg _) h₂).trans (h i x)
  rw [orTest,orTest,sub_sub_sub_cancel_left,abs_sub_comm]
  simpa using he univ

end Juntas
