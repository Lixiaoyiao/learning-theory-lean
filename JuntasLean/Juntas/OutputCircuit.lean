import Juntas.HalfCircuit

/-! Construction of all public probabilities of the one-dimensional
channel by fixed arithmetic circuits. The only comparisons are on
indices and digits, not on the unknown atom weights. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE.Template
open Formula
variable {B C H q : ℕ} {E : Type} [Fintype E]
    (σ : Noise E B) (m : Moduli B C H q)

theorem uniform_cell {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] (f : X → Y)
    (t : Y) (hx : Fintype.card X < width E q) :
    Cost σ C q 5 (fun _ => ((Law.uniform X).map f).w t) := by
  have hq := roomy (E := E) (q := q)
  rw [Law.map_w,Law.prob,Law.mean]
  refine Builds.sum (r := 3) (g := fun x (_ : Domain σ C) => (Law.uniform X).w x *
    @ite ℝ (f x = t) (Classical.propDecidable _) 1 0) hq hx.le ?_
  intro x
  have hh : Cost σ C q 2 (fun _ => (Law.uniform X).w x) :=
    (Builds.one (by omega : 1 < width E q)).div (Builds.nat hx) hq
  exact hh.mul (flag σ (f x = t)) hq

include m in
theorem strict_drift : Fintype.card (Fin (C^23)) < width E q := by
  refine lt_of_le_of_lt (b := q) ?_ width_q
  rw [Fintype.card_fin,m.modulus]
  exact Nat.pow_le_pow_right (by have := m.big; omega) (by decide)

variable [NeZero C]

include m in
theorem route_cost (a t : Fin H) (z : Bool) :
    Cost σ C q 8 (fun i => (routeK (source σ i) C a z).w t) := by
  cases z
  · exact (column σ a t).mono (by have := roomy (E:=E) (q:=q); omega) (by decide)
  refine Builds.sum (r := 6) (g := fun x i => (tripleLaw (source σ i).μ).w x *
    ((Law.uniform (Fin (C^23))).map (driftOut σ C a x)).w t) roomy width_error ?_
  exact fun x => (triple σ x).mul
    (uniform_cell σ _ t (strict_drift (E:=E) m)) roomy

def repair (i : Domain σ C) : Repaired (source σ i) C H :=
  (repaired_data (source σ i) m i.property).choose

theorem branches (a : Fin H) (z : Bool) :
    Cost σ C q 13 (fun i => ((repair σ m i).π a).w z) := by
  exact (choose_cost σ m a z).congr (fun i =>
    ((repaired_data (source σ i) m i.property).choose_spec.2 a z).symm)

theorem centers (a : Fin H) :
    Cost σ C q 15 (fun i => (repair σ m i).W a) := by
  let w := fun i : Domain σ C =>
    rawWeight (plain (H := H) C) (plainK (source σ i) C) ((source σ i).p^3)
  have hn : H/C < width E q := by
    have hh := width_q (E := E) (q := q)
    have := m.half
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hs : Cost σ C q 13 (fun i => ∑ j : Fin (H/C), w i (stripe m.divH (residue C a,j))) :=
    Builds.sum (r := 11) (g := fun j i => w i (stripe m.divH (residue C a,j)))
      roomy (by rw [Fintype.card_fin]; exact hn.le) (fun _ => raw_cost σ m _)
  refine (((Builds.nat hn).div hs roomy).mul (raw_cost σ m a) roomy).congr ?_
  intro i
  exact congrFun (repaired_data (source σ i) m i.property).choose_spec.1.symm a

theorem two_slots : Fintype.card Bool ≤ width E q := by
  rw [Fintype.card_bool]
  exact le_trans (by decide : 2 ≤ 3) roomy

theorem mixed_route (a t : Fin H) :
    Cost σ C q 16 (fun i =>
      (((repair σ m i).π a).bind (routeK (source σ i) C a)).w t) :=
  Builds.sum (r := 14) (g := fun z i =>
    ((repair σ m i).π a).w z * (routeK (source σ i) C a z).w t)
    roomy two_slots (fun z => (branches σ m a z).mul (route_cost σ m a t z) roomy)

theorem density (t : Fin H) :
    Cost σ C q 19 (fun i => (repair σ m i).P t) :=
  Builds.sum (r := 17) (g := fun a i =>
    (repair σ m i).W a * (((repair σ m i).π a).bind (routeK (source σ i) C a)).w t)
    roomy (width_half m) (fun a => (centers σ m a).mul (mixed_route σ m a t) roomy)

variable [NeZero q]
theorem rules (a : Fin H) (D : ZMod q) :
    Cost σ C q 16 (fun i => ((repair σ m i).rule q a).w D) :=
  Builds.sum (r := 14) (g := fun z i => ((repair σ m i).π a).w z *
    ((Law.uniform (Fin (C^23))).map (fun t => (mode C a z t : ZMod q))).w D)
    roomy two_slots (fun z => (branches σ m a z).mul
      (uniform_cell σ _ D (strict_drift (E:=E) m)) roomy)

def realized (i : Domain σ C) : Half (source σ i) C H q :=
  let A := repair σ m i
  ⟨A.W,A.P,A.rule q,A.reserve,A.balanced,A.balanced_output m,A.precise,A.projected m⟩

end Juntas.LWE.Template
