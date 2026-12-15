import Juntas.AssumptionH

/-! Theorem 1 and Corollary 20 as conditional nonexistence results.
Only a uniform polynomial overhead for the specified composed test
is used. No random tape, kernel or table depends on the secret. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.LWE

abbrev StreamFamily := ∀ n, StreamMachine n

def Successful (A : StreamFamily) (T : ℕ → ℕ) (P : ∀ n, PAC.Concept n) :=
  ∀ᶠ n in atTop, (A n).learns (T n) (P n)

structure Via (C : LweModel) (n N k T : ℕ → ℕ) (A : StreamFamily) where
  test : ∀ d, SourceTest d
  exactTest : ∀ᶠ d in atTop, (A (n d)).implements d (N d) (k d) (test d)
  uniformCost : C.PolynomialIn test (workSize n (T ∘ n))

variable {n N k T r : ℕ → ℕ} {A : StreamFamily} {P : ∀ n, PAC.Concept n}
    {β c ε δ a : ℝ} {C : LweModel}

theorem behavior_exists
    (h : ∀ᶠ d in atTop, Ready d (n d) (N d) (k d) (r d) (T (n d)) (c^2*d)) :
    ∃ f : ∀ d, SourceTest d, ∀ᶠ d in atTop, (A (n d)).implements d (N d) (k d) (f d) := by
  let G := fun d => Ready d (n d) (N d) (k d) (r d) (T (n d)) (c^2*d)
  have he (d) : ∃ f : SourceTest d, G d → (A (n d)).implements d (N d) (k d) f := by
    by_cases hg : G d
    · obtain ⟨f,hf⟩ := (A (n d)).implementation hg
      exact ⟨f,fun _ => hf⟩
    exact ⟨fun _ => 0,fun hh => (hg hh).elim⟩
  choose f hf using he
  exact ⟨f,h.mono fun d hd => hf d hd⟩

theorem rules_out (V : Via C n N k T A) (hh : H C β c) (hb : 0 < β)
    (hn : Below β n) (ht : Below β (T ∘ n))
    (hg : Tendsto n atTop atTop)
    (hr : ∀ᶠ d in atTop, Ready d (n d) (N d) (k d) (r d) (T (n d)) (c^2*d))
    (hp : ∀ᶠ d in atTop, PAC.junta (n d) (r d) ≤ P (n d)) :
    ¬ Successful A T P := by
  intro ha
  apply hh.excludes hb hn ht V.uniformCost
  filter_upwards [hr,hp,hg.eventually ha,V.exactTest] with d hd h₁ h₂ h₃
  exact (A _).reduction hd h₃ h₁ h₂

abbrev LogVia (C : LweModel) (T : ℕ → ℕ) (A : StreamFamily) :=
  Via C logInput logColumns sparsity T A

theorem log_barrier (V : LogVia C T A) (hh : H C β c)
    (hc : 1 ≤ c) (hb : 1/2 < β) (hb' : β ≤ 1)
    (ht : Below β (T ∘ logInput))
    (hp : ∀ᶠ n in atTop, PAC.junta n (Nat.log 2 n) ≤ P n) : ¬ Successful A T P :=
  rules_out V hh (by linarith) (log_input_below hb) ht input_tends
    (ready_log hc (ht.subexp hb')) (input_tends.eventually hp)

theorem polynomial_lower_1 (V : LogVia C T A) (hh : H C β c)
    (hc : 1 ≤ c) (hb : 1/2 < β) (hb' : β ≤ 1) (ht : Poly T)
    (hp : ∀ᶠ n in atTop, PAC.junta n (Nat.log 2 n) ≤ P n) : ¬ Successful A T P :=
  log_barrier V hh hc hb hb' (compose_poly ht input_tends
    (show Fast (sourceScale β) logInput from log_input_below hb) (by linarith)) hp

theorem endpoint_lower_1 (V : LogVia C T A) (hh : H C 1 c)
    (hc : 1 ≤ c) (ht : Fast endpoint T)
    (hp : ∀ᶠ n in atTop, PAC.junta n (Nat.log 2 n) ≤ P n) : ¬ Successful A T P :=
  log_barrier V hh hc (by norm_num) le_rfl (below_one (endpoint_transfer T ht)) hp

theorem three_classes_1 (V : LogVia C T A) (hh : H C β c)
    (hc : 1 ≤ c) (hb : 1/2 < β) (hb' : β ≤ 1) (ht : Below β (T ∘ logInput)) :
    (¬ Successful A T (fun n => PAC.junta n (Nat.log 2 n))) ∧
    (¬ Successful A T (fun n => PAC.trees n n)) ∧
    (¬ Successful A T (fun n => PAC.formulas n n)) :=
  ⟨log_barrier V hh hc hb hb' ht (Eventually.of_forall (fun _ => le_rfl)),
    log_barrier V hh hc hb hb' ht tree_class,log_barrier V hh hc hb hb' ht formula_class⟩

theorem near_lower_20 (V : LogVia C T A)
    (hh : H C (1-δ/4) c) (hc : 1 ≤ c)
    (hd : 0 < δ) (hd' : δ < 1) (ha : 0 < a)
    (ht : ∀ᶠ n in atTop, (T n:ℝ) ≤ exp (a*(log n)^(2-δ)))
    (hp : ∀ᶠ n in atTop, PAC.junta n (Nat.log 2 n) ≤ P n) : ¬ Successful A T P :=
  log_barrier V hh hc (by linarith) (by linarith)
    (near_quadratic T hd hd' (by linarith) ha ht) hp

theorem tiny_lower_20 (V : Via C (Small.size ε) (Small.columns ε) (Small.chosen ε) T A)
    (hh : H C 1 c) (hc : 1 ≤ c) (he : 0 < ε) (ht : Poly T)
    (hp : ∀ᶠ n in atTop, PAC.junta n (Small.bound ε n) ≤ P n) : ¬ Successful A T P := by
  have hn := Small.size_tends ε
  have hs := below_one (Small.size_small he)
  have hT : Below 1 (T ∘ Small.size ε) := compose_poly (β := 1) ht hn hs (by norm_num)
  exact rules_out (r := Small.bound ε ∘ Small.size ε) V hh (by norm_num) hs hT hn
    (ready_tiny hc he (hT.subexp le_rfl)) (hn.eventually hp)

end Juntas.LWE
