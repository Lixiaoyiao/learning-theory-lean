import Juntas.Stage
import Juntas.Half
import Juntas.AffineIndices

/-! Polynomial arithmetic circuits for the corrected half interval.
One syntax tree works simultaneously for *every* admissible choice
of the probabilities on the fixed digit alphabet. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE.Template
open Formula
variable {B C H q : ℕ} {E : Type} [Fintype E]
    (σ : Noise E B) (m : Moduli B C H q)

abbrev Domain (σ : Noise E B) (C : ℕ) :=
  { μ : Law E // 1/(2*C:ℝ) ≤ μ.w σ.z }

def source (i : Domain σ C) : Noise E B := { σ with μ := i.val }

theorem admissible (i : Domain σ C) : 1/(2*C:ℝ) ≤ (source σ i).p := i.property

def width (E : Type) [Fintype E] (q : ℕ) :=
  128 + q^9 + (Fintype.card E)^3

abbrev Cost (σ : Noise E B) (C q : ℕ) (r : ℕ) (f : Domain σ C → ℝ) :=
  Builds (fun i : Domain σ C => i.val.w) (width E q) r f

theorem roomy : 3 ≤ width E q := by unfold width; omega

theorem width_q : q < width E q := by
  have hh := Nat.le_self_pow (by decide : 9 ≠ 0) q
  unfold width
  omega

include m in
theorem width_half : Fintype.card (Fin H) ≤ width E q := by
  rw [Fintype.card_fin]
  have hh := width_q (E := E) (q := q)
  have := m.half
  omega

include m in
theorem width_drift : Fintype.card (Fin (C^23)) ≤ width E q := by
  rw [Fintype.card_fin]
  refine le_trans (b := q) ?_ width_q.le
  rw [m.modulus]
  exact Nat.pow_le_pow_right (by have := m.big; omega) (by decide)

theorem width_error : Fintype.card (Tri E) ≤ width E q := by
  unfold Tri
  rw [Fintype.card_prod,Fintype.card_prod,← mul_assoc,← pow_two,← pow_succ]
  exact Nat.le_add_left _ _

theorem flag (P : Prop) [Decidable P] :
    Cost σ C q 1 (fun _ => if P then 1 else 0) := by
  have h := roomy (E := E) (q := q)
  by_cases he : P
  · simp only [if_pos he]
    exact Builds.one (by omega)
  simp only [if_neg he]
  exact Builds.zero.mono (by omega) (by decide)

theorem triple (x : Tri E) :
    Cost σ C q 2 (fun i => (tripleLaw (source σ i).μ).w x) := by
  have he := roomy (E := E) (q := q)
  exact (Builds.atom x.1).mul ((Builds.atom x.2.1).mul (Builds.atom x.2.2) he) he

theorem prob {P : Tri E → Prop} :
    Cost σ C q 5 (fun i => (tripleLaw (source σ i).μ).prob P) := by
  refine Builds.sum (r := 3) (g := fun x i =>
    (tripleLaw (source σ i).μ).w x * @ite ℝ (P x) (Classical.propDecidable _) 1 0)
    roomy width_error ?_
  exact fun x => (triple σ x).mul (flag σ (P x)) roomy

theorem column (a t : Fin H) :
    Cost σ C q 5 (fun i => (plainK (source σ i) C a).w t) := by
  simp only [plainK,Law.map_w]
  exact prob σ (P := fun x => dest a (offset C 0 (σ.digits x)) = t)

include m in
theorem load_cost (t : Fin H) :
    Cost σ C q 8 (fun i => load (source σ i) C t) := by
  refine Builds.sum (r := 6) (g := fun a i => plain C a * (plainK (source σ i) C a).w t)
    roomy (width_half (E := E) m) ?_
  exact fun a => (flag σ (mid (radius C) a)).mul (column σ a t) roomy

include m in
theorem deficit_cost (a : Fin H) :
    Cost σ C q 10 (fun i => deficit (plain C) (plainK (source σ i) C) ((source σ i).p^3) a) := by
  have he := roomy (E := E) (q := q)
  have ht : Cost σ C q 1 (fun _ => 1) := Builds.one (by omega)
  exact (ht.sub (load_cost σ m a) he).div ((Builds.atom σ.z).pow he 3) he

include m in
theorem raw_cost (a : Fin H) :
    Cost σ C q 11 (fun i => rawWeight (plain C) (plainK (source σ i) C) ((source σ i).p^3) a) :=
  (flag σ (mid (radius C) a)).add (deficit_cost σ m a) roomy

include m in
theorem choose_cost (a : Fin H) (z : Bool) :
    Cost σ C q 13 (fun i => branchWeight (plain C) (plainK (source σ i) C)
      ((source σ i).p^3) a z) := by
  have he := roomy (E := E) (q := q)
  have ht : Cost σ C q 1 (fun _ => 1) := Builds.one (by omega)
  have hx := (deficit_cost σ m a).div (raw_cost σ m a) he
  cases z
  · exact ht.sub hx he
  exact hx.mono (by omega) (by decide)

end Juntas.LWE.Template
