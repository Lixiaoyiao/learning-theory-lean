import A4CHConceptNames
import A4CHInternalEnumeration

/-! Binary-real labels separate their named function graphs via the
preimages of the countably indexed coordinate events. -/

open Lattice A4Borel
open scoped bSet Flypitch

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The coordinate event of all named binary reals containing `n`. -/
def namedCoordinate (n : bSet B) : bSet B :=
  bSet.subset.mk (u := binaryReals) (fun i => n ∈ᴮ (binaryReals : bSet B).func i)

theorem namedCoordinate_mem (n y : bSet B) :
    (y ∈ᴮ namedCoordinate n) = (y ∈ᴮ binaryReals) ⊓ (n ∈ᴮ y) :=
  comprehension_mem_value binaryReals (fun y => n ∈ᴮ y) bSet.B_ext_mem_right y

private theorem binaryReal_subset_of_coordinates {Γ : B} {y z : bSet B}
    (hy : Γ ≤ y ∈ᴮ binaryReals)
    (h : Γ ≤ ⨅ n : bSet B, (n ∈ᴮ bSet.omega) ⟹ ((y ∈ᴮ namedCoordinate n) ⟹ (z ∈ᴮ namedCoordinate n))) :
    Γ ≤ y ⊆ᴮ z := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro n
  rw [← deduction]
  let Δ := Γ ⊓ (n ∈ᴮ y)
  have hn : Δ ≤ n ∈ᴮ bSet.omega :=
    bSet.mem_of_mem_subset (bSet.bv_powerset_spec.mpr (inf_le_left.trans hy)) inf_le_right
  have hAt : Δ ≤ (y ∈ᴮ namedCoordinate n) ⟹ (z ∈ᴮ namedCoordinate n) :=
    (le_inf (inf_le_left.trans (h.trans (iInf_le _ n))) hn).trans bv_imp_elim
  have hIn : Δ ≤ y ∈ᴮ namedCoordinate n := (le_inf (inf_le_left.trans hy) inf_le_right).trans_eq
    (namedCoordinate_mem n y).symm
  exact ((le_inf hAt hIn).trans bv_imp_elim).trans ((namedCoordinate_mem n z).le.trans inf_le_right)

/-- Equality of arbitrary internal binary reals follows from equality of
their natural-coordinate event memberships. -/
theorem binaryReal_eq_of_coordinates {Γ : B} {y z : bSet B}
    (hy : Γ ≤ y ∈ᴮ binaryReals) (hz : Γ ≤ z ∈ᴮ binaryReals)
    (h : Γ ≤ ⨅ n : bSet B, (n ∈ᴮ bSet.omega) ⟹ biimp (y ∈ᴮ namedCoordinate n) (z ∈ᴮ namedCoordinate n)) :
    Γ ≤ y =ᴮ z := by
  apply bSet.subset_ext
  · apply binaryReal_subset_of_coordinates hy
    apply le_iInf
    intro n
    rw [← deduction]
    exact ((le_inf (inf_le_left.trans (h.trans (iInf_le _ n))) inf_le_right).trans bv_imp_elim).trans biimp_mp
  · apply binaryReal_subset_of_coordinates hz
    apply le_iInf
    intro n
    rw [← deduction]
    exact ((le_inf (inf_le_left.trans (h.trans (iInf_le _ n))) inf_le_right).trans bv_imp_elim).trans biimp_mpr

def namedOutputIn (f x U : bSet B) : B :=
  ⨆ y : bSet B, (y ∈ᴮ U) ⊓ (bSet.pair x y ∈ᴮ f)

private theorem outputIn_to_value {Γ : B} {X Y f x y U : bSet B}
    (hf : Γ ≤ bSet.is_function X Y f) (hxy : Γ ≤ bSet.pair x y ∈ᴮ f)
    (h : Γ ≤ namedOutputIn f x U) : Γ ≤ y ∈ᴮ U := by
  refine (le_inf h le_rfl).trans ?_
  unfold namedOutputIn
  rw [iSup_inf_eq']
  apply iSup_le
  intro z
  have he : ((z ∈ᴮ U) ⊓ (bSet.pair x z ∈ᴮ f)) ⊓ Γ ≤ z =ᴮ y :=
    bSet.eq_of_is_function_of_eq (inf_le_right.trans hf) bSet.bv_refl
    (inf_le_left.trans inf_le_right) (inf_le_right.trans hxy)
  exact bSet.mem_congr he bSet.bv_refl (inf_le_left.trans inf_le_left)

private theorem outputIn_le_value {Γ : B} {X Y f x y U : bSet B}
    (hf : Γ ≤ bSet.is_function X Y f) (hxy : Γ ≤ bSet.pair x y ∈ᴮ f) :
    Γ ⊓ namedOutputIn f x U ≤ y ∈ᴮ U :=
  outputIn_to_value (inf_le_left.trans hf) (inf_le_left.trans hxy) inf_le_right

private theorem value_le_outputIn {Γ : B} {f x y U : bSet B}
    (hxy : Γ ≤ bSet.pair x y ∈ᴮ f) : Γ ⊓ (y ∈ᴮ U) ≤ namedOutputIn f x U :=
  le_iSup_of_le y (le_inf inf_le_right (inf_le_left.trans hxy))

/-- All coordinate preimages, as truth values at named source points. -/
def agreesOnCoordinatePreimages (X f g : bSet B) : B :=
  ⨅ x : bSet B, (x ∈ᴮ X) ⟹ ⨅ n : bSet B, (n ∈ᴮ bSet.omega) ⟹
    biimp (namedOutputIn f x (namedCoordinate n)) (namedOutputIn g x (namedCoordinate n))

private theorem concept_outputs_eq {Γ : B} {X f g x y z : bSet B}
    (hf : Γ ≤ bSet.is_function X binaryReals f) (hg : Γ ≤ bSet.is_function X binaryReals g)
    (h : Γ ≤ agreesOnCoordinatePreimages X f g)
    (hx : Γ ≤ x ∈ᴮ X) (hy : Γ ≤ y ∈ᴮ binaryReals) (hz : Γ ≤ z ∈ᴮ binaryReals)
    (hfy : Γ ≤ bSet.pair x y ∈ᴮ f) (hgz : Γ ≤ bSet.pair x z ∈ᴮ g) : Γ ≤ y =ᴮ z := by
  apply binaryReal_eq_of_coordinates hy hz
  have hx' := (le_inf (h.trans (iInf_le _ x)) hx).trans bv_imp_elim
  apply le_iInf
  intro n
  rw [← deduction]
  let U := namedCoordinate n
  let Δ := Γ ⊓ (n ∈ᴮ bSet.omega)
  have he : Δ ≤ biimp (namedOutputIn f x U) (namedOutputIn g x U) :=
    (le_inf (inf_le_left.trans (hx'.trans (iInf_le _ n))) inf_le_right).trans bv_imp_elim
  apply le_inf
  · rw [← deduction]
    have hz' : Δ ⊓ (y ∈ᴮ U) ≤ namedOutputIn g x U :=
      (le_inf (inf_le_left.trans (he.trans biimp_mp))
        (value_le_outputIn (inf_le_left.trans hfy))).trans bv_imp_elim
    exact outputIn_to_value (inf_le_left.trans (inf_le_left.trans hg))
      (inf_le_left.trans (inf_le_left.trans hgz)) hz'
  · rw [← deduction]
    have hy' : Δ ⊓ (z ∈ᴮ U) ≤ namedOutputIn f x U :=
      (le_inf (inf_le_left.trans (he.trans biimp_mpr))
        (value_le_outputIn (inf_le_left.trans hgz))).trans bv_imp_elim
    exact outputIn_to_value (inf_le_left.trans (inf_le_left.trans hf))
      (inf_le_left.trans (inf_le_left.trans hfy)) hy'

private theorem concept_subset_of_coordinatePreimages {Γ : B} {X f g : bSet B}
    (hf : Γ ≤ bSet.is_function X binaryReals f) (hg : Γ ≤ bSet.is_function X binaryReals g)
    (h : Γ ≤ agreesOnCoordinatePreimages X f g) : Γ ≤ f ⊆ᴮ g := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro p
  rw [← deduction]
  let Δ := Γ ⊓ (p ∈ᴮ f)
  obtain ⟨x,hx,y,hy,hp⟩ := bSet.mem_prod_iff₂.mp
    (bSet.mem_of_mem_subset (inf_le_left.trans (bSet.subset_prod_of_is_function hf)) inf_le_right :
      Δ ≤ p ∈ᴮ bSet.prod X binaryReals)
  have hfy : Δ ≤ bSet.pair x y ∈ᴮ f := bSet.mem_congr hp bSet.bv_refl inf_le_right
  let hG : Δ ≤ bSet.is_function X binaryReals g := inf_le_left.trans hg
  let z := bSet.function_eval hG x hx
  have hz : Δ ≤ (z ∈ᴮ binaryReals) ⊓ (bSet.pair x z ∈ᴮ g) := bSet.function_eval_spec
  have he : Δ ≤ y =ᴮ z := concept_outputs_eq (inf_le_left.trans hf) (inf_le_left.trans hg)
    (inf_le_left.trans h) hx hy (hz.trans inf_le_left) hfy (hz.trans inf_le_right)
  have hpz : Δ ≤ p =ᴮ bSet.pair x z := bSet.bv_trans hp (bSet.pair_congr bSet.bv_refl he)
  exact bSet.mem_congr (bSet.bv_symm hpz) bSet.bv_refl (hz.trans inf_le_right)

/-- A concept with binary-real labels is uniquely determined by its
sequence of coordinate preimages in the internal model. -/
theorem concept_eq_of_coordinatePreimages {Γ : B} {X f g : bSet B}
    (hf : Γ ≤ bSet.is_function X binaryReals f) (hg : Γ ≤ bSet.is_function X binaryReals g)
    (h : Γ ≤ agreesOnCoordinatePreimages X f g) : Γ ≤ f =ᴮ g := by
  apply bSet.subset_ext (concept_subset_of_coordinatePreimages hf hg h)
  apply concept_subset_of_coordinatePreimages hg hf
  unfold agreesOnCoordinatePreimages at *
  apply le_iInf
  intro x
  rw [← deduction]
  have hx : Γ ⊓ (x ∈ᴮ X) ≤ ⨅ n : bSet B, (n ∈ᴮ bSet.omega) ⟹
      biimp (namedOutputIn f x (namedCoordinate n)) (namedOutputIn g x (namedCoordinate n)) :=
    (le_inf (inf_le_left.trans (h.trans (iInf_le _ x))) inf_le_right).trans bv_imp_elim
  apply le_iInf
  intro n
  rw [biimp_comm]
  exact hx.trans (iInf_le _ n)

#print axioms namedCoordinate_mem
#print axioms binaryReal_eq_of_coordinates
#print axioms concept_eq_of_coordinatePreimages

end A4CH
