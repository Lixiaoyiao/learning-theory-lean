import Juntas.Validation
import Juntas.Protocol

/-! Section 4. Elimination of adaptive queries by running a single
training tape against every possible answer string. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas
variable {ι X H Ω : Type} [Fintype X] [Fintype Ω] {q : ℕ}

def checkCount (q : ℕ) := 512 * (q+8)

theorem checkCount_bound (q : ℕ) :
    (Fintype.card (Cube (Fin q)) : ℝ) *
      (2 * exp (-(checkCount q : ℝ) * (1/32)^2 / (2*(1/2)^2))) ≤ 1/100 := by
  simp only [Cube,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,checkCount]
  push_cast
  rw [show -(512*((q:ℝ)+8)) * (1/32)^2 / (2*(1/2)^2) = -(((q:ℝ)+8)*1) by ring,
    exp_neg, show (q:ℝ) + 8 = ((q+8 : ℕ) : ℝ) by push_cast; rfl,exp_nat_mul]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp (1:ℝ)]) (q+8)
  rw [pow_add (2:ℝ)] at h
  have e := exp_pos 1
  field_simp
  linarith [show (0:ℝ) ≤ 2^q by positivity]

variable (eval : H → X → Ω → Bool)

def bestTape (p : Plan ι H q) (xs : Fin (checkCount q) → Example X × Ω) :
    Cube (Fin q) :=
  (Finset.exists_min_image univ
    (fun t : Cube (Fin q) => empirical (loss (eval (p.runTape t))) xs)
    univ_nonempty).choose

def selectTape (p : Plan ι H q) (xs : Fin (checkCount q) → Example X × Ω) : H :=
  p.runTape (bestTape eval p xs)

omit [Fintype X] [Fintype Ω] in
theorem selectTape_min (p : Plan ι H q) (f : Cube ι → Bool)
    (xs : Fin (checkCount q) → Example X × Ω) :
    empirical (loss (eval (selectTape eval p xs))) xs ≤
    empirical (loss (eval (p.run f))) xs := by
  obtain ⟨t,ht⟩ := p.tape_complete f
  rw [← ht]
  exact (Finset.exists_min_image univ
    (fun t : Cube (Fin q) => empirical (loss (eval (p.runTape t))) xs)
    univ_nonempty).choose_spec.2 t (mem_univ _)

theorem selectTape_correct (μ : Law (Example X)) (ν : Law Ω)
    (p : Plan ι H q) (f : Cube ι → Bool)
    (hp : risk μ ν (eval (p.run f)) ≤ 1/4) :
    1-1/100 ≤ ((μ.prodLaw ν).iid (checkCount q)).prob
      (fun xs => risk μ ν (eval (selectTape eval p xs)) ≤ 5/16) := by
  have hb (i : Cube (Fin q)) := loss_range (eval (p.runTape i))
  apply Law.prob_compl_le
  have hn : 0 < checkCount q := by unfold checkCount; omega
  refine le_trans (Law.prob_mono _ ?_) (((μ.prodLaw ν).simultaneous hb (by norm_num)
      (by norm_num : (0:ℝ) < 1/32) hn).trans (checkCount_bound q))
  intro xs hx
  by_contra! h
  obtain ⟨t,ht⟩ := p.tape_complete f
  have h1 := abs_lt.mp (h t)
  rw [ht] at h1
  have h2 := abs_lt.mp (h (bestTape eval p xs))
  unfold risk at hp hx
  unfold selectTape at hx
  have h3 := selectTape_min eval p f xs
  unfold selectTape at h3
  linarith


variable {R : Type} [Fintype R] [Fintype H] {m : ℕ}
    (ν : Law Ω) (coins : Law R)
    (A : (Fin m → Example X) → R → Plan ι H q)

def removeMQ : Learner X H (m + checkCount q) :=
  fun z => coins.bind fun r => (ν.iid (checkCount q)).map fun c =>
    selectTape eval (A (z ∘ Fin.castAdd (checkCount q)) r)
      (fun i => (z (Fin.natAdd m i),c i))

def hybridSuccess (μ : Law (Example X)) (f : Cube ι → Bool) :=
  ((μ.iid m).prodLaw coins).prob fun z => risk μ ν (eval ((A z.1 z.2).run f)) ≤ 1/4

theorem removeMQ_correct (μ : Law (Example X)) (f : Cube ι → Bool) :
    hybridSuccess eval ν coins A μ f * (1-1/100) ≤
      success ν eval (removeMQ eval ν coins A) μ (5/16) := by
  let g (z : (Fin m → Example X) × R) := ((μ.prodLaw ν).iid (checkCount q)).prob
      (fun xs => risk μ ν (eval (selectTape eval (A z.1 z.2) xs)) ≤ 5/16)
  unfold hybridSuccess
  refine le_trans (Law.lower_of_good _ _ (g := g) (fun _ => Law.prob_nonneg _ _)
    (fun z h => selectTape_correct eval μ ν (A z.1 z.2) f h)) ?_
  apply le_of_eq
  rw [Law.mean_prodLaw,success,Law.prob_bind,Law.iid_append,Law.mean_map,Law.mean_prodLaw]
  apply congrArg (μ.iid m).mean
  funext x
  have hh (y : Fin (checkCount q) → Example X) :
      Fin.append x y ∘ Fin.castAdd (checkCount q) = x := by funext i; simp
  simp only [removeMQ,hh,Fin.append_right,Law.prob_bind,Law.prob_map]
  conv_rhs => rw [Law.mean_comm]
  apply congrArg coins.mean
  funext r
  unfold g
  rw [Law.iid_prod,Law.prob_map,Law.prob,Law.mean_prodLaw]
  rfl

theorem removeMQ_success (μ : Law (Example X)) (f : Cube ι → Bool)
    (h : 2/3 ≤ hybridSuccess eval ν coins A μ f) :
    2/3-1/100 ≤ success ν eval (removeMQ eval ν coins A) μ (5/16) := by
  linarith [removeMQ_correct eval ν coins A μ f]

end Juntas
