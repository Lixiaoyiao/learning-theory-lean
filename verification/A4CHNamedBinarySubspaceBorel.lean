import A4CHNamedCountableProductBorel
import A4CHCollapseCountableProductTargets

/-! Coordinate generators and measurable singletons on named binary
real subspaces. All statements include mixed Boolean-valued points. -/

open A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedBinarySubspaceCoordinate (Y : bSet B) (n : ℕ) : bSet B :=
  bSet.subset.mk (u := Y) (fun i => bSet.of_nat n ∈ᴮ Y.func i)

theorem namedBinarySubspaceCoordinate_mem (Y y : bSet B) (n : ℕ) :
    (y ∈ᴮ namedBinarySubspaceCoordinate Y n) = (y ∈ᴮ Y) ⊓ (bSet.of_nat n ∈ᴮ y) :=
  comprehension_mem_value _ _ bSet.B_ext_mem_right y

abbrev namedBinarySubspaceGeneratorGraph (Y : bSet B) :=
  namedNaturalSequence (namedBinarySubspaceCoordinate Y)

def namedBinarySubspaceGenerators (Y : bSet B) : bSet B :=
  bSet.image bSet.omega (bSet.bv_powerset Y) (namedBinarySubspaceGeneratorGraph Y)

abbrev namedBinarySubspaceBorel (Y : bSet B) :=
  generatedBorelName Y (namedBinarySubspaceGenerators Y)

theorem namedBinarySubspaceGeneratorGraph_typed (Y : bSet B) :
    (⊤ : B) ≤ bSet.is_func' bSet.omega (bSet.bv_powerset Y) (namedBinarySubspaceGeneratorGraph Y) := by
  refine le_inf (namedNaturalSequence_functional _) (le_iInf fun a => ?_)
  rw [← deduction,top_inf_eq,bSet.mem_unfold]
  apply iSup_le
  intro i
  apply le_iSup_of_le (namedBinarySubspaceCoordinate Y i.down)
  exact le_inf (le_top.trans (bSet.bv_powerset_spec.mp bSet.subset.mk_subset))
    (bSet.mem_congr (bSet.pair_congr (bSet.bv_symm inf_le_right) bSet.bv_refl) bSet.bv_refl
      (le_top.trans (namedNaturalSequence_pair (namedBinarySubspaceCoordinate Y) i.down)))

theorem namedBinarySubspaceCoordinate_measurable (Y : bSet B) (n : ℕ) :
    (⊤ : B) ≤ namedBinarySubspaceCoordinate Y n ∈ᴮ namedBinarySubspaceBorel Y := by
  have h : (⊤ : B) ≤ namedBinarySubspaceCoordinate Y n ∈ᴮ namedBinarySubspaceGenerators Y := by
    apply bSet.mem_image_iff.mpr
    exact ⟨bSet.bv_powerset_spec.mp bSet.subset.mk_subset,
      le_iSup_of_le (bSet.of_nat n) (le_inf bSet.of_nat_mem_omega (namedNaturalSequence_pair (namedBinarySubspaceCoordinate Y) n))⟩
  exact bSet.mem_of_mem_subset (generatedBorelName_contains bSet.image_subset) h

set_option maxHeartbeats 950000 in
/-- Checked coordinates separate any actual pair of named binary real
points, because any member name of either point is a natural number. -/
theorem namedBinarySubspaceCoordinates_separate {G : B} {Y : bSet B}
    (hY : G ≤ Y ⊆ᴮ binaryReals) (x y : bSet B) :
    ((G ⊓ (x ∈ᴮ Y)) ⊓ (y ∈ᴮ Y)) ⊓
      (⨅ i : ℕ, biimp (x ∈ᴮ namedBinarySubspaceCoordinate Y i)
        (y ∈ᴮ namedBinarySubspaceCoordinate Y i)) ≤ x =ᴮ y := by
  let D := ((G ⊓ (x ∈ᴮ Y)) ⊓ (y ∈ᴮ Y)) ⊓
    (⨅ i : ℕ, biimp (x ∈ᴮ namedBinarySubspaceCoordinate Y i)
      (y ∈ᴮ namedBinarySubspaceCoordinate Y i))
  have hD : D ≤ G := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hX : D ≤ x ∈ᴮ Y := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hZ : D ≤ y ∈ᴮ Y := inf_le_left.trans inf_le_right
  have hUnder (w : bSet B) (hw : D ≤ w ∈ᴮ Y) : D ≤ w ⊆ᴮ bSet.omega :=
    bSet.bv_powerset_spec.mpr (bSet.mem_of_mem_subset (hD.trans hY) hw)
  have hAt (n : ℕ) : D ≤ biimp (bSet.of_nat n ∈ᴮ x) (bSet.of_nat n ∈ᴮ y) := by
    have h := (inf_le_right : D ≤ _).trans
      (iInf_le (fun i : ℕ => biimp (x ∈ᴮ namedBinarySubspaceCoordinate Y i)
        (y ∈ᴮ namedBinarySubspaceCoordinate Y i)) n)
    rw [namedBinarySubspaceCoordinate_mem,namedBinarySubspaceCoordinate_mem] at h
    exact le_inf (deduction.mp ((le_inf (inf_le_left.trans (h.trans biimp_mp))
      (le_inf (inf_le_left.trans hX) inf_le_right)).trans (bv_imp_elim.trans inf_le_right)))
      (deduction.mp ((le_inf (inf_le_left.trans (h.trans biimp_mpr))
        (le_inf (inf_le_left.trans hZ) inf_le_right)).trans (bv_imp_elim.trans inf_le_right)))
  have step (u v : bSet B) (hu : D ≤ u ∈ᴮ Y)
      (hBits : ∀ n : ℕ, D ≤ (bSet.of_nat n ∈ᴮ u) ⟹ (bSet.of_nat n ∈ᴮ v)) : D ≤ u ⊆ᴮ v := by
    apply namedEvent_subset_of_mem
    intro a
    have ha : D ⊓ (a ∈ᴮ u) ≤ a ∈ᴮ bSet.omega :=
      bSet.mem_of_mem_subset (inf_le_left.trans (hUnder u hu)) inf_le_right
    have ha' := ha.trans_eq (bSet.mem_unfold (u := a) (v := (bSet.omega : bSet B)))
    refine (le_inf le_rfl ha').trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    have he : (D ⊓ (a ∈ᴮ u)) ⊓ ((bSet.omega : bSet B).bval i ⊓ (a =ᴮ bSet.omega.func i)) ≤ a =ᴮ bSet.of_nat i.down :=
      inf_le_right.trans inf_le_right
    have hb := bSet.mem_congr he bSet.bv_refl (inf_le_left.trans inf_le_right)
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl
      ((le_inf (inf_le_left.trans (inf_le_left.trans (hBits i.down))) hb).trans bv_imp_elim)
  exact bSet.subset_ext (step x y hX (fun n => (hAt n).trans biimp_mp))
    (step y x hZ (fun n => (hAt n).trans biimp_mpr))

#print axioms namedBinarySubspaceGeneratorGraph_typed
#print axioms namedBinarySubspaceCoordinates_separate

end A4CH
