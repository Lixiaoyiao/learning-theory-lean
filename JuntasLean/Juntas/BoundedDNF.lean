import Juntas.Consistent
import Juntas.Containment
import Juntas.CountBounds

/-! For a bounded number of DNF terms, enumerate short clauses only.
Each negative point is excluded by one clause retained from the
positive examples. This includes the empty DNF and empty terms. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.PAC
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L m : ℕ}

abbrev Clause (ι : Type) := Finset (ι × Bool)
def sat (C : Clause ι) (x : Cube ι) := ∃ p ∈ C, x p.1 = p.2
def cnf (T : Finset (Clause ι)) (x : Cube ι) := decide (∀ C ∈ T, sat C x)

omit [Fintype ι] [DecidableEq ι] in
theorem excludes {T : Finset (Term ι)} {x : Cube ι} (h : dnf T x = false) :
    ∃ C : Clause ι, C.card ≤ T.card ∧ ¬sat C x ∧ ∀ y, dnf T y = true → sat C y := by
  have hn (p : ↥T) : ∃ i : ↥p.val.vars, x i ≠ p.val.pattern i := by
    by_contra! hh
    have he : dnf T x = true := by
      rw [dnf,decide_eq_true_eq]
      exact ⟨p.val,p.property,by rw [Term.holds,decide_eq_true_eq]; exact hh⟩
    simp [h] at he
  choose i hi using hn
  let lit (p : ↥T) := ((i p).val,p.val.pattern (i p))
  refine ⟨univ.image lit,card_image_le.trans (by rw [card_univ,Fintype.card_coe]),?_,?_⟩
  · rintro ⟨t,ht,he⟩
    obtain ⟨p,_,rfl⟩ := mem_image.mp ht
    exact hi p he
  intro y hy
  rw [dnf,decide_eq_true_eq] at hy
  obtain ⟨p,hp,he⟩ := hy
  rw [Term.holds,decide_eq_true_eq] at he
  exact ⟨lit ⟨p,hp⟩,mem_image_of_mem _ (mem_univ _),he _⟩

def retained (L : ℕ) (z : Fin m → Example (Cube ι)) :=
  (monomials (ι × Bool) L).filter (fun C => ∀ j, (z j).2 = true → sat C (z j).1)

def learnFormula (L : ℕ) (z : Fin m → Example (Cube ι)) := cnf (retained L z)

theorem formula_consistent {T : Finset (Term ι)} (hT : T.card ≤ L)
    (z : Fin m → Example (Cube ι)) (hz : fits (dnf T) z) :
    fits (learnFormula L z) z := by
  intro j
  rw [learnFormula,cnf]
  cases he : (z j).2 with
  | true =>
    rw [decide_eq_true_eq]
    exact fun C hc => (mem_filter.mp hc).2 j he
  | false =>
    rw [decide_eq_false_iff_not]
    obtain ⟨C,hc,hn,hp⟩ := excludes ((hz j).trans he)
    intro h
    exact hn (h C (mem_filter.mpr ⟨mem_monomials.mpr (hc.trans hT),
      fun i hi => hp _ ((hz i).trans hi)⟩))

theorem bounded_dnf {T : Finset (Term ι)} (hT : T.card ≤ L) (m : ℕ) (ε : ℝ) :
    1-2^dimPoly (Fintype.card ι*2) L * exp (-(m:ℝ)*ε) ≤
      ((labeled (dnf T)).iid m).prob (fun z => error (labeled (dnf T)) (learnFormula L z) ≤ ε) := by
  let C := (monomials (ι × Bool) L).powerset.image cnf
  have hc : (C.card:ℝ) ≤ 2^dimPoly (Fintype.card ι*2) L := by
    have he : C.card ≤ 2^dimPoly (Fintype.card ι*2) L := by
      apply card_image_le.trans
      rw [card_powerset,dim_monomials,Fintype.card_prod,Fintype.card_bool]
    exact_mod_cast he
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hc (exp_pos _).le) 1)
    (consistent_uniform _ _ C ?_)
  intro z hz
  exact ⟨mem_image_of_mem cnf (mem_powerset.mpr (filter_subset _ _)),formula_consistent hT z hz⟩

end Juntas.PAC
