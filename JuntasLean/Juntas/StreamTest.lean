import Juntas.Stream
import Juntas.Ready

noncomputable section
open Finset
open scoped Classical
namespace Juntas.Clock.Stream
variable {X H R Ω : Type} [Fintype X] [Fintype H] [Fintype R] [Fintype Ω] {B : ℕ}
    (A : Stream X H R Ω)

def routine (B : ℕ) : Learner X H B :=
  fun x => A.seed.map fun r => ((A.train r).run (A.feed x)).2

theorem average (h : A.Fits B) (μ : Law (Example X)) :
    (μ.iid (B+400)).mean (A.timed h).score =
      validation A.coins A.eval (A.routine B) μ 400 := by
  let f := fun (y : Fin 400 → Example X) (x : Fin B → Example X) =>
    (A.seed.prodLaw (A.coins.iid 400)).mean (fun w =>
      A.answer ((A.train w.1).run (A.feed x)).2 y w.2)
  refine (mean_partition μ B f).trans ?_
  rw [validation,Law.mean_bind]
  apply congrArg (μ.iid B).mean
  funext x
  simp only [f,Law.mean_prodLaw,routine,Law.mean_map]
  rw [Law.mean_comm]
  apply congrArg A.seed.mean
  funext r
  rw [accept,Law.iid_prod,Law.prob_map,Law.prob,Law.mean_prodLaw]
  rfl

end Juntas.Clock.Stream

namespace Juntas.LWE
open Clock Gaussian
variable {n d N k r B : ℕ} {U : ℝ} [NeZero (N.choose k)]
    {H R Ω : Type} [Fintype H] [Fintype R] [Fintype Ω]

theorem Ready.streaming (h : Ready d n N k r B U) (V : Device d n k N)
    (A : Clock.Stream (Cube (Fin n)) H R Ω) (hf : A.Fits B)
    (hs : ∀ f : Cube (Fin n) → Bool, IsJunta f r →
      2/3-1/20 ≤ success A.coins A.eval (A.routine B) (labeled f) (1/4)) :
    Distinguishes d (modulus d) (wrap (zero_lt_one.trans_le h.width) (modulus d))
      (95/100) (V.pilotTest (A.timed hf)) := by
  letI : Nonempty (Weight (Fin N) k) := weight_inhabited
    (by rw [Fintype.card_fin]; exact h.legal)
  refine V.pilot_gap _ h.large h.active h.narrow h.width h.caps ?_
  rw [Device.pilotLaw,Timed.clean,Law.mean_bind,le_sub_iff_add_le]
  refine le_trans (le_of_eq ((Law.uniform (Weight (Fin N) k)).mean_const _).symm) ?_
  apply Law.mean_mono
  intro S
  obtain ⟨T,ht,he⟩ := (V.code.planted S.val (mem_powersetCard.mp S.property).2).1
  rw [A.average,A.average,← le_sub_iff_add_le]
  exact sharp_gap A.coins A.eval _ _ (hs _ ⟨T,ht.trans h.target,he⟩)

end Juntas.LWE
