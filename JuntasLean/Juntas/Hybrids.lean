import Juntas.Joint

/-! A randomized one-row hybrid. The construction samples all rows
except the index occupied by the challenge. Other rows can be simulated
conditionally on a public matrix. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

variable {A X : Type} [Fintype A] [Fintype X] {m : ℕ}
namespace Law

theorem mean_average {I : Type} [Fintype I] [Nonempty I] (μ : Law X) (f : X → I → ℝ) :
    μ.mean (fun x => avg (f x)) = avg (fun i => μ.mean (fun x => f x i)) := by
  simp_rw [← mean_uniform]
  exact mean_comm _ _ f

theorem mean_div (μ : Law X) (g : X → ℝ) (c : ℝ) :
    μ.mean (fun x => g x / c) = μ.mean g / c := by
  simp only [div_eq_mul_inv,mean_mul]

theorem mean_complement (μ : Law X) (g : X → ℝ) :
    μ.mean (fun x => 1 - g x) = 1 - μ.mean g := by rw [mean_sub,mean_const]

theorem uniform_bool (g : Bool → ℝ) :
    (uniform Bool).mean g = (g true + g false)/2 := by
  rw [mean_uniform,avg,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]

end Law

def rowStage (P N : Law X) (k : ℕ) (i : Fin m) := if i.val < k then P else N

def challengeAt (P N : Law X) (g : (Fin m → X) → ℝ) (i : Fin m) (x : X) :=
  (Law.piLaw (rowStage P N i.val)).mean fun z => g (Function.update z i x)

def oneRow (P N : Law X) (g : (Fin m → X) → ℝ) (x : X) :=
  avg fun i => challengeAt P N g i x

theorem oneRow_test (P N : Law X) {g : (Fin m → X) → ℝ} (hg : Test g) (hm : 0 < m) :
    Test (oneRow P N g) := by
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  intro x
  rw [oneRow,← Law.mean_uniform]
  exact Law.test_mean _ fun _ => Law.test_mean _ fun _ => hg _

theorem challenge_law (P N : Law X) (g : (Fin m → X) → ℝ) (i : Fin m) :
    P.mean (challengeAt P N g i) - N.mean (challengeAt P N g i) =
    (Law.piLaw (rowStage P N (i.val+1))).mean g - (Law.piLaw (rowStage P N i.val)).mean g := by
  let μ : Fin m → Law X := rowStage P N i.val
  let ν : Fin m → Law X := rowStage P N (i.val+1)
  have he (j : Fin m) (hj : j ≠ i) : μ j = ν j := by
    have h' : j.val ≠ i.val := fun h => hj (Fin.ext h)
    simp only [μ,ν,rowStage]
    split <;> split <;> first | rfl | omega
  have hm : μ i = N := if_neg (lt_irrefl _)
  have hn : ν i = P := if_pos (Nat.lt_succ_self _)
  have h₁ := Law.coordinate μ ν i he g
  have h₂ := Law.resample μ i g
  rw [hm, Law.mean_comm] at h₂
  rw [hn, Law.mean_comm] at h₁
  exact congrArg₂ (· - ·) h₁.symm h₂.symm

theorem hybrid_identity (P N : Law X) (g : (Fin m → X) → ℝ) (hm : 0 < m) :
    P.mean (oneRow P N g) - N.mean (oneRow P N g) =
      ((P.iid m).mean g - (N.iid m).mean g) / m := by
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let F (j : ℕ) := (Law.piLaw (rowStage (m := m) P N j)).mean g
  have he : (∑ i : Fin m, (F (i.val+1) - F i.val)) = F m - F 0 := by
    rw [← Finset.sum_range_sub F m,← Fin.sum_univ_eq_sum_range]
  have h₀ : F 0 = (N.iid m).mean g := by
    have hh : rowStage P N 0 = (fun _ : Fin m => N) := by funext i; simp [rowStage]
    simp only [F,hh,Law.iid]
  have h₁ : F m = (P.iid m).mean g := by
    have hh : rowStage P N m = (fun _ : Fin m => P) := by funext i; simp [rowStage]
    simp only [F,hh,Law.iid]
  unfold oneRow
  rw [Law.mean_average _ (fun x i => challengeAt P N g i x),
    Law.mean_average _ (fun x i => challengeAt P N g i x),← avg_sub,avg,Fintype.card_fin]
  rw [← h₁,← h₀,← he]
  congr 1
  exact sum_congr rfl fun i _ => challenge_law P N g i

theorem public_hybrid (p : Law A) (P N : A → Law X)
    (g : A → (Fin m → X) → ℝ) (hm : 0 < m) :
    p.mean (fun a => (P a).mean (oneRow (P a) (N a) (g a))) -
    p.mean (fun a => (N a).mean (oneRow (P a) (N a) (g a))) =
      (p.mean (fun a => ((P a).iid m).mean (g a)) -
        p.mean (fun a => ((N a).iid m).mean (g a))) / m := by
  rw [← Law.mean_sub,← Law.mean_sub p (fun a => ((P a).iid m).mean (g a)),← Law.mean_div]
  exact congrArg p.mean (funext fun a => hybrid_identity _ _ _ hm)


def twoBranches (P N : A → Law X) (F G : A → (Fin m → X) → ℝ) (a : A) (x : X) :=
  (1 - oneRow (P a) (N a) (F a) x + oneRow (P a) (N a) (G a) x) / 2

omit [Fintype A] in
theorem twoBranches_test (P N : A → Law X) {F G : A → (Fin m → X) → ℝ}
    (hf : ∀ a, Test (F a)) (hg : ∀ a, Test (G a)) (hm : 0 < m) (a : A) :
    Test (twoBranches P N F G a) := by
  intro x
  obtain ⟨h₀,h₁⟩ := oneRow_test (P a) (N a) (hf a) hm x
  obtain ⟨h₂,h₃⟩ := oneRow_test (P a) (N a) (hg a) hm x
  unfold twoBranches
  constructor <;> linarith

def multiMean (p : Law A) (P : A → Law X) (g : A → (Fin m → X) → ℝ) :=
  p.mean (fun a => ((P a).iid m).mean (g a))

def advantage (p : Law A) (P N : A → Law X) (D : A → X → ℝ) :=
  p.mean (fun a => (P a).mean (D a)) - p.mean (fun a => (N a).mean (D a))

theorem twoBranches_gap (p : Law A) (P N : A → Law X) (F G : A → (Fin m → X) → ℝ)
    (hm : 0 < m) :
    advantage p P N (twoBranches P N F G) =
      (multiMean p N F - multiMean p P F + (multiMean p P G - multiMean p N G)) / (2*m) := by
  have he (a : A) : twoBranches P N F G a = fun x =>
      (1 - oneRow (P a) (N a) (F a) x + oneRow (P a) (N a) (G a) x) / 2 := rfl
  unfold advantage multiMean
  simp only [he,Law.mean_div,Law.mean_add,Law.mean_sub,Law.mean_const]
  have hh := public_hybrid p P N F hm
  have hk := public_hybrid p P N G hm
  rw [mul_comm (2:ℝ) (m:ℝ)]
  simp only [div_mul_eq_div_div,sub_div,add_div] at hh hk ⊢
  linarith only [hh,hk]

end Juntas
