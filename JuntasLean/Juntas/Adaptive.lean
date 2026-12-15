import Juntas.BadFlats
import Juntas.Hypergeom

/-! Adaptive decision trees with unrestricted computation between
queries. A public input and a random tape can index arbitrary trees.
All the negative branches are retained in the lower bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K Y X R : Type} [Field K] [AddCommGroup Y] [Module K Y]
  [Fintype X] {g q : ℕ}

inductive Queries (K : Type) [Field K] {Y R : Type} [AddCommGroup Y] [Module K Y]
    (g : ℕ) : ℕ → (Y → R) → Prop
  | done (q : ℕ) (r : R) : Queries K g q (fun _ => r)
  | ask {q : ℕ} {P : Y → Prop} {a b : Y → R} (h : Flat K g P)
      (yes : Queries K g q a) (no : Queries K g q b) :
      Queries K g (q+1) (fun y => if P y then a y else b y)

theorem all_negative (ρ : Law X) (y : X → Y) (target : X → R) {d u : ℝ}
    (hd : 0 ≤ d) (hb : FlatBound K ρ y g d)
    (hu : ∀ r, ρ.prob (fun x => r = target x) ≤ u) {f : Y → R}
    (hf : Queries K g q f) :
    ρ.prob (fun x => f (y x) = target x) ≤ 2*q*d + u := by
  induction hf with
  | done t r => exact (hu r).trans (le_add_of_nonneg_left (by positivity))
  | @ask t P a b hp _ _ _ ih =>
    refine le_trans (ρ.prob_mono ?_) ((ρ.prob_or (fun x => P (y x))
      (fun x => b (y x) = target x)).trans ((add_le_add (hb P hp) ih).trans ?_))
    · intro x hx
      by_cases h : P (y x)
      · exact .inl h
      exact .inr (by simpa only [if_neg h] using hx)
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

/-- A collection of predetermined queries, with any postprocessing. -/
theorem nonadaptive {I : Type} (S : Finset I) (P : I → Y → Prop)
    (hp : ∀ i ∈ S, Flat K g (P i))
    (f : Y → R) (h : ∀ x y, (∀ i ∈ S, P i x ↔ P i y) → f x = f y)
    (hq : S.card ≤ q) : Queries K g q f := by
  induction S using Finset.induction_on generalizing q f with
  | empty =>
    rw [show f = fun _ => f 0 from funext (fun x => h x 0 (by simp))]
    exact Queries.done _ _
  | insert i S hi ih =>
    cases q with
    | zero => simp [hi] at hq
    | succ q =>
      have hs : S.card ≤ q := by simpa [hi] using hq
      have hb (b : Prop) : ∃ f' : Y → R, Queries K g q f' ∧ ∀ x, (P i x ↔ b) → f' x = f x := by
        let ok (x z : Y) := (P i z ↔ b) ∧ ∀ j ∈ S, P j x ↔ P j z
        let action (x : Y) : R := if h : ∃ z, ok x z then f h.choose else f 0
        have he (x y : Y) (hxy : ∀ j ∈ S, P j x ↔ P j y) : action x = action y := by
          have ho : ok x = ok y := by
            funext z
            apply propext
            unfold ok
            exact and_congr_right (fun _ => forall_congr' (fun j => forall_congr'
              (fun hj => iff_congr (hxy j hj) Iff.rfl)))
          unfold action
          rw [ho]
        refine ⟨action,ih (fun j hj => hp _ (mem_insert_of_mem hj)) action he hs,fun x hx => ?_⟩
        have hu : ∃ z, ok x z := ⟨x,hx,fun _ _ => Iff.rfl⟩
        rw [show action x = f hu.choose from dif_pos hu]
        symm
        apply h
        intro j hj
        rcases mem_insert.mp hj with rfl|hj'
        · exact hx.trans hu.choose_spec.1.symm
        exact hu.choose_spec.2 _ hj'
      obtain ⟨a,ha,ea⟩ := hb True
      obtain ⟨b,hb,eb⟩ := hb False
      have hc := Queries.ask (hp i (mem_insert_self _ _)) ha hb
      convert hc using 1
      funext y
      by_cases hy : P i y
      · rw [if_pos hy,ea y (iff_true_intro hy)]
      rw [if_neg hy,eb y (iff_false_intro hy)]

end Juntas.Decoding
