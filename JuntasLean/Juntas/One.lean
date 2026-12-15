import Juntas.PowerClock
import Juntas.EntropyCondition
import Juntas.TinyDimensions
import Juntas.TinyEmbed

/-! Theorems 1, 13 and Corollary 20. We state the reduction and the
actual quantitative growth conclusion, with a separate source
hypothesis needed to turn the reduction into an impossibility. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.LWE

structure SourceConsequence (β c : ℝ) (n T : ℕ → ℕ) : Prop where
  rate : ∀ p : ℕ, Below β (fun d => (n d + d + T (n d))^p)
  advantage : ∀ᶠ d in atTop, SourceGap d (c^2*d) (1/3)

variable {T M : ℕ → ℕ} {c β ε δ C : ℝ} {P : ∀ n, PAC.Concept n}

def LogTask (P : ∀ n, PAC.Concept n) (M T : ℕ → ℕ) :=
  (∀ᶠ n in atTop, PAC.junta n (Nat.log 2 n) ≤ P n) ∧
    (∀ᶠ n in atTop, M n ≤ T n) ∧ ∀ᶠ n in atTop, PAC.Passive (P n) (M n)

theorem log_reduction_clock (hc : 1 ≤ c) (hb : 1/2 < β) (hb' : β ≤ 1)
    (ht : Below β (T ∘ logInput)) (hl : LogTask P M T) :
    SourceConsequence β c logInput T := by
  have hm : Subexp (M ∘ logInput) :=
    (ht.subexp hb').mono (input_tends.eventually hl.2.1)
  refine ⟨source_poly (by linarith) (log_input_below hb) ht,?_⟩
  filter_upwards [log_reduction hc hm,input_tends.eventually hl.1,
    input_tends.eventually hl.2.2] with d hh hp hL
  exact hh (hL.as_junta hp)

theorem polynomial_1 (hc : 1 ≤ c) (hb : 1/2 < β) (hb' : β ≤ 1)
    (ht : Poly T) (hl : LogTask P M T) : SourceConsequence β c logInput T :=
  log_reduction_clock hc hb hb' (compose_poly ht input_tends
    (show Fast (sourceScale β) logInput from log_input_below hb) (by linarith)) hl

theorem endpoint_1 (hc : 1 ≤ c) (ht : Fast endpoint T)
    (hl : LogTask P M T) : SourceConsequence 1 c logInput T :=
  log_reduction_clock hc (by norm_num) le_rfl (below_one (endpoint_transfer T ht)) hl

theorem near_20 (hc : 1 ≤ c) (hd : 0 < δ) (hd' : δ < 1) (hC : 0 < C)
    (ht : ∀ᶠ n in atTop, (T n:ℝ) ≤ exp (C*(log n)^(2-δ)))
    (hl : LogTask P M T) :
    ∃ β : ℝ, 1/2 < β ∧ β < 1 ∧ SourceConsequence β c logInput T := by
  refine ⟨1-δ/4,by linarith,by linarith,?_⟩
  exact log_reduction_clock hc (by linarith) (by linarith)
    (near_quadratic T hd hd' (by linarith) hC ht) hl

theorem tree_class : ∀ᶠ n in atTop, PAC.junta n (Nat.log 2 n) ≤ PAC.trees n n :=
  (eventually_ge_atTop 1).mono (fun _ hn => PAC.junta_tree (Nat.pow_log_le_self _ (by omega)))

theorem formula_class : ∀ᶠ n in atTop, PAC.junta n (Nat.log 2 n) ≤ PAC.formulas n n :=
  (eventually_ge_atTop 1).mono (fun _ hn => PAC.junta_formula (Nat.pow_log_le_self _ (by omega)))

theorem iterated_20 (hc : 1 ≤ c) (he : 0 < ε) (ht : Poly T)
    (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hl : ∀ᶠ n in atTop, PAC.Passive (PAC.junta n (Small.bound ε n)) (M n)) :
    SourceConsequence 1 c (Small.size ε) T := by
  have hn := Small.size_tends ε
  have hs := below_one (Small.size_small he)
  have hT : Below 1 (T ∘ Small.size ε) :=
    compose_poly (β := 1) ht hn hs (by norm_num)
  have hM : Subexp (M ∘ Small.size ε) := (hT.subexp le_rfl).mono (hn.eventually hm)
  have hk := (Small.dimension_eventually ε).mono (fun _ h => And.intro h.1 (And.intro h.2.1 h.2.2.1))
  have hh := reduction_eventually (n := Small.size ε) (r := Small.bound ε ∘ Small.size ε)
    hc (Small.tiny_columns he) hM (Small.tiny_entropy ε) hk
    ((Small.fits_eventually he).mono fun d h => ⟨padding_lower (Small.original ε d),h⟩)
  refine ⟨source_poly (by norm_num) hs hT,?_⟩
  filter_upwards [hh,hn.eventually hl] with d h₁ h₂
  exact h₁ (h₂.as_junta le_rfl)

end Juntas.LWE
