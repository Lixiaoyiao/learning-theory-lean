import A4CHNamedMeasureAtoms

/-! The atomic training branch is a genuine internally countable set of
point atoms of the named training law. The zero-coordinate tuple is
represented by the empty function, including on mixed names. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedIdentityGraph (X : bSet B) : bSet B :=
  namedPairRelation X X (fun x y => x =ᴮ y)

theorem namedIdentityGraph_pair (X x y : bSet B) :
    (bSet.pair x y ∈ᴮ namedIdentityGraph X) = ((x ∈ᴮ X) ⊓ (y ∈ᴮ X)) ⊓ (x =ᴮ y) :=
  namedPairRelation_mem X X _ (fun _ => bSet.B_ext_bv_eq_left) (fun _ => bSet.B_ext_bv_eq_right) x y

theorem namedIdentityGraph_functional {Γ : B} (X : bSet B) : Γ ≤ bSet.is_func (namedIdentityGraph X) := by
  apply le_iInf
  intro x
  apply le_iInf
  intro z
  apply le_iInf
  intro y
  apply le_iInf
  intro v
  rw [← deduction,← deduction,namedIdentityGraph_pair,namedIdentityGraph_pair]
  have hy := (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)) :
    (Γ ⊓ ((((x ∈ᴮ X) ⊓ (y ∈ᴮ X)) ⊓ (x =ᴮ y)) ⊓ (((z ∈ᴮ X) ⊓ (v ∈ᴮ X)) ⊓ (z =ᴮ v)))) ⊓ (x =ᴮ z) ≤ x =ᴮ y)
  exact bSet.bv_trans (bSet.bv_symm hy) (bSet.bv_trans inf_le_right
    (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))))

theorem namedIdentityGraph_labelFiber {Γ : B} {X x : bSet B} (hx : Γ ≤ x ∈ᴮ X) :
    Γ ≤ namedLabelFiber X (namedIdentityGraph X) x =ᴮ ({x} : bSet B) := by
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro y
    rw [← deduction,namedLabelFiber_mem,namedIdentityGraph_pair]
    exact bSet.mem_singleton_of_eq (bSet.bv_symm (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro y
    rw [← deduction,namedLabelFiber_mem,namedIdentityGraph_pair]
    have he : Γ ⊓ (y ∈ᴮ ({x} : bSet B)) ≤ y =ᴮ x := bSet.eq_mem_singleton inf_le_right
    have hy : Γ ⊓ (y ∈ᴮ ({x} : bSet B)) ≤ y ∈ᴮ X :=
      bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (inf_le_left.trans hx)
    exact le_inf hy (le_inf (le_inf hy (inf_le_left.trans hx)) he)

def namedTrainingPointAtoms (S nulls : bSet B) : bSet B :=
  namedNonnullLabels S S (namedIdentityGraph S) nulls

theorem namedTrainingPointAtoms_mem (S nulls s : bSet B) :
    (s ∈ᴮ namedTrainingPointAtoms S nulls) = (s ∈ᴮ S) ⊓ (({s} : bSet B) ∈ᴮ nulls)ᶜ := by
  rw [namedTrainingPointAtoms,namedNonnullLabels_mem]
  let P := namedLabelFiber S (namedIdentityGraph S) s
  have he : (s ∈ᴮ S) ≤ P =ᴮ ({s} : bSet B) := namedIdentityGraph_labelFiber le_rfl
  exact le_antisymm
    (le_inf inf_le_left ((le_inf (inf_le_left.trans he) inf_le_right).trans
      (bSet.B_ext_neg (h := bSet.B_ext_mem_left) P {s})))
    (le_inf inf_le_left ((le_inf (bSet.bv_symm (inf_le_left.trans he)) inf_le_right).trans
      (bSet.B_ext_neg (h := bSet.B_ext_mem_left) {s} P)))

/-- Countability of the actual training point atoms from elementary
properties of the named training probability graph. -/
theorem namedTrainingPointAtoms_countable {Γ : B} {S borel measure reals nulls : bSet B}
    (hAdd : Γ ≤ namedStrictMeasureAdditive (namedProbabilityAbove measure reals))
    (hBound : Γ ≤ namedStrictMeasureBounded S (namedProbabilityAbove measure reals))
    (hSingle : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ S) ⟹ (({s} : bSet B) ∈ᴮ borel))
    (hApprox : Γ ≤ ⨅ A : bSet B, (A ∈ᴮ borel) ⟹
      ((A ∈ᴮ nulls)ᶜ ⟹ ⨆ k : ℕ, namedProbabilityAbove measure reals A (labelFiberThreshold k))) :
    Γ ≤ bSet.injects_into (namedTrainingPointAtoms S nulls) bSet.omega := by
  let G := namedIdentityGraph S
  have hFiber {Δ : B} {u v : bSet B} (h : Δ ≤ u =ᴮ v) :
      Δ ≤ namedLabelFiber S G u =ᴮ namedLabelFiber S G v := by
    have step (u v : bSet B) (hh : Δ ≤ u =ᴮ v) : Δ ≤ namedLabelFiber S G u ⊆ᴮ namedLabelFiber S G v := by
      rw [bSet.subset_unfold']
      apply le_iInf
      intro x
      rw [← deduction,namedLabelFiber_mem,namedLabelFiber_mem]
      exact le_inf (inf_le_right.trans inf_le_left)
        ((le_inf (inf_le_left.trans hh) (inf_le_right.trans inf_le_right)).trans
          (bSet.B_ext_pair_mem_right u v))
    exact bSet.subset_ext (step u v h) (step v u (bSet.bv_symm h))
  have hExt (r : ℚ) : bSet.B_ext (fun s => namedProbabilityAbove measure reals (namedLabelFiber S G s) r) :=
    bSet.B_ext_term (fun A => namedProbabilityAbove measure reals A r) (namedLabelFiber S G)
      (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf
        (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_left) bSet.B_ext_const)) hFiber
  apply namedNonnullLabels_countable (namedIdentityGraph_functional S) hAdd hBound hExt
  apply le_iInf
  intro s
  rw [← deduction]
  let Δ := Γ ⊓ (s ∈ᴮ S)
  have he : Δ ≤ namedLabelFiber S G s =ᴮ ({s} : bSet B) := namedIdentityGraph_labelFiber inf_le_right
  have hm : Δ ≤ namedLabelFiber S G s ∈ᴮ borel :=
    bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl
      ((le_inf (inf_le_left.trans (hSingle.trans (iInf_le _ s))) inf_le_right).trans bv_imp_elim)
  exact (le_inf (inf_le_left.trans (hApprox.trans (iInf_le _ (namedLabelFiber S G s)))) hm).trans bv_imp_elim

def namedIidTrainingTuple (X : bSet B) (n : ℕ) : bSet B :=
  bSet.functions (bSet.check'' (fun j : Fin n => bSet.of_nat j.val)) X

theorem namedIidTrainingTuple_functional {Γ : B} {X s : bSet B} (n : ℕ)
    (hs : Γ ≤ s ∈ᴮ namedIidTrainingTuple X n) : Γ ≤ bSet.is_func s :=
  (bSet.mem_functions_iff.mp hs).trans (inf_le_left.trans inf_le_left)

theorem namedIidTrainingTuple_zero {Γ : B} (X : bSet B) :
    Γ ≤ namedIidTrainingTuple X 0 =ᴮ ({∅} : bSet B) := by
  let D : bSet B := bSet.check'' (fun j : Fin 0 => bSet.of_nat j.val)
  have hD (x : bSet B) : (x ∈ᴮ D) = ⊥ := by
    rw [bSet.mem_unfold]
    change (⨆ j : Fin 0, (⊤ : B) ⊓ (x =ᴮ bSet.of_nat j.val)) = ⊥
    exact le_antisymm (iSup_le (fun j : Fin 0 => Fin.elim0 j)) bot_le
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro s
    rw [← deduction]
    let Δ := Γ ⊓ (s ∈ᴮ namedIidTrainingTuple X 0)
    have hs := bSet.mem_functions_iff.mp (show Δ ≤ s ∈ᴮ bSet.functions D X from inf_le_right)
    have hSub : Δ ≤ s ⊆ᴮ (∅ : bSet B) := by
      rw [bSet.subset_unfold']
      apply le_iInf
      intro p
      rw [← deduction]
      have hProd : Δ ⊓ (p ∈ᴮ s) ≤ p ∈ᴮ bSet.prod D X :=
        bSet.mem_of_mem_subset (inf_le_left.trans (hs.trans inf_le_right)) inf_le_right
      obtain ⟨u,hu,v,hv,he⟩ := bSet.mem_prod_iff₂.mp hProd
      exact (hu.trans_eq (hD u)).trans bot_le
    exact bSet.mem_singleton_of_eq (bSet.subset_ext bSet.empty_subset hSub)
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro s
    rw [← deduction]
    have h0 : Γ ≤ (∅ : bSet B) ∈ᴮ bSet.functions D X := by
      apply bSet.mem_functions_iff.mpr
      refine le_inf (le_inf ?_ ?_) bSet.empty_subset
      · apply le_iInf
        intro a
        apply le_iInf
        intro b
        apply le_iInf
        intro y
        apply le_iInf
        intro z
        rw [← deduction]
        exact (bSet.bot_of_mem_empty (inf_le_right.trans inf_le_left)).trans bot_le
      · apply le_iInf
        intro a
        rw [hD]
        exact le_top.trans (imp_top_iff_le.mpr bot_le).ge
    exact bSet.mem_congr (bSet.eq_of_mem_singleton inf_le_right) bSet.bv_refl (inf_le_left.trans h0)

#print axioms namedTrainingPointAtoms_countable
#print axioms namedIidTrainingTuple_zero

end A4CH


