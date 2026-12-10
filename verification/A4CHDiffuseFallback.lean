import A4CHPrefixMajorityGraph

/-! The actual checked-coordinate fallback uses the first training input
outside the named atom set. It never reads a test point. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Boolean event that a checked coordinate is the first live coordinate. -/
def firstLiveCoordinate {n : ℕ} (w : Fin n → B) (j : Fin n) : B :=
  w j ⊓ (⨆ k : {k : Fin n // k < j}, w k.val)ᶜ

theorem iSup_firstLiveCoordinate {n : ℕ} (w : Fin n → B) :
    (⨆ j : Fin n, firstLiveCoordinate w j) = ⨆ j : Fin n, w j := by
  apply le_antisymm
  · exact iSup_le fun j => inf_le_left.trans (le_iSup _ j)
  · apply iSup_le
    intro j
    induction j using (wellFounded_lt (α := Fin n)).induction with
    | h j ih =>
      let E : B := ⨆ k : {k : Fin n // k < j}, w k.val
      have he : w j = (w j ⊓ Eᶜ) ⊔ (w j ⊓ E) := by rw [← inf_sup_left,compl_sup_eq_top,inf_top_eq]
      rw [he]
      exact sup_le (le_iSup (firstLiveCoordinate w) j)
        (inf_le_right.trans (iSup_le fun k : {k : Fin n // k < j} => ih k.val k.property))

theorem firstLiveCoordinate_disjoint {n : ℕ} (w : Fin n → B) {j k : Fin n} (hne : j ≠ k) :
    firstLiveCoordinate w j ⊓ firstLiveCoordinate w k ≤ ⊥ := by
  have step (a b : Fin n) (hlt : a < b) : firstLiveCoordinate w a ⊓ firstLiveCoordinate w b ≤ ⊥ := by
    have hp : firstLiveCoordinate w a ⊓ firstLiveCoordinate w b ≤ ⨆ l : {l : Fin n // l < b}, w l.val :=
      inf_le_left.trans (inf_le_left.trans (le_iSup_of_le ⟨a,hlt⟩ le_rfl))
    exact (le_inf hp (inf_le_right.trans inf_le_right)).trans_eq inf_compl_eq_bot
  rcases lt_or_gt_of_ne hne with h | h
  · exact step j k h
  · rw [inf_comm]
    exact step k j h

def diffuseInputAt (X atoms training : bSet B) (j : ℕ) (x : bSet B) : B :=
  ((x ∈ᴮ X) ⊓ (x ∈ᴮ atoms)ᶜ) ⊓ (bSet.pair (bSet.of_nat j) x ∈ᴮ training)

private theorem diffuseInputAt_training_ext (X atoms x : bSet B) (j : ℕ) :
    bSet.B_ext (fun s => diffuseInputAt X atoms s j x) :=
  bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_right

def diffuseCoordinateValue (X atoms training : bSet B) (j : ℕ) : B :=
  ⨆ x : bSet B, diffuseInputAt X atoms training j x

def diffuseTrainingValue (X atoms training : bSet B) (n : ℕ) : B :=
  ⨆ j : Fin n, diffuseCoordinateValue X atoms training j.val

/-- The selected (nonfallback-default) output records both the least
diffuse coordinate and the value of its input under the label injection. -/
def chosenDiffuseValue (X atoms embed training output : bSet B) (n : ℕ) : B :=
  ⨆ j : Fin n, firstLiveCoordinate (fun k => diffuseCoordinateValue X atoms training k.val) j ⊓
    ⨆ x : bSet B, diffuseInputAt X atoms training j.val x ⊓ (bSet.pair x output ∈ᴮ embed)

def diffuseFallbackValue (X atoms embed default training output : bSet B) (n : ℕ) : B :=
  chosenDiffuseValue X atoms embed training output n ⊔
    ((diffuseTrainingValue X atoms training n)ᶜ ⊓ (output =ᴮ default))

private theorem diffuseCoordinateValue_ext (X atoms : bSet B) (j : ℕ) :
    bSet.B_ext (fun s => diffuseCoordinateValue X atoms s j) :=
  bSet.B_ext_iSup (h := fun x => diffuseInputAt_training_ext X atoms x j)

private theorem firstDiffuse_ext (X atoms : bSet B) {n : ℕ} (j : Fin n) :
    bSet.B_ext (fun s => firstLiveCoordinate (fun k => diffuseCoordinateValue X atoms s k.val) j) :=
  bSet.B_ext_inf (diffuseCoordinateValue_ext X atoms j.val)
    (bSet.B_ext_neg (h := bSet.B_ext_iSup (h := fun k : {k : Fin n // k < j} =>
      diffuseCoordinateValue_ext X atoms k.val.val)))

theorem diffuseFallbackValue_ext_training (X atoms embed default y : bSet B) (n : ℕ) :
    bSet.B_ext (fun s => diffuseFallbackValue X atoms embed default s y n) :=
  bSet.B_ext_sup
    (h₁ := bSet.B_ext_iSup (h := fun j => bSet.B_ext_inf (firstDiffuse_ext X atoms j)
      (bSet.B_ext_iSup (h := fun x => bSet.B_ext_inf (diffuseInputAt_training_ext X atoms x j.val)
        bSet.B_ext_const))))
    (h₂ := bSet.B_ext_inf (bSet.B_ext_neg (h := bSet.B_ext_iSup (h := fun j =>
      diffuseCoordinateValue_ext X atoms (j : Fin n).val))) bSet.B_ext_const)

theorem diffuseFallbackValue_ext_label (X atoms embed default s : bSet B) (n : ℕ) :
    bSet.B_ext (fun y => diffuseFallbackValue X atoms embed default s y n) :=
  bSet.B_ext_sup
    (h₁ := bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const
      (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right))))
    (h₂ := bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left)

theorem chosenDiffuseValue_le_live (X atoms embed s y : bSet B) (n : ℕ) :
    chosenDiffuseValue X atoms embed s y n ≤ diffuseTrainingValue X atoms s n :=
  iSup_le fun j => inf_le_left.trans (inf_le_left.trans (le_iSup (fun k : Fin n => diffuseCoordinateValue X atoms s k.val) j))

theorem diffuseFallbackValue_total {Γ : B} {X Y atoms embed default s : bSet B} (n : ℕ)
    (hEmbed : Γ ≤ bSet.is_total X Y embed) (hD : Γ ≤ default ∈ᴮ Y) :
    Γ ≤ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ diffuseFallbackValue X atoms embed default s y n := by
  let P (j : Fin n) := diffuseCoordinateValue X atoms s j.val
  let e := diffuseTrainingValue X atoms s n
  have hs : Γ = (Γ ⊓ e) ⊔ (Γ ⊓ eᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [hs]
  apply sup_le
  · change Γ ⊓ (⨆ j : Fin n, P j) ≤ _
    rw [← iSup_firstLiveCoordinate P,inf_iSup_eq']
    apply iSup_le
    intro j
    let Δ := Γ ⊓ firstLiveCoordinate P j
    have hx : Δ ≤ ⨆ x : bSet B, diffuseInputAt X atoms s j.val x := inf_le_right.trans inf_le_left
    refine (le_inf le_rfl hx).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro x
    let Ξ := Δ ⊓ diffuseInputAt X atoms s j.val x
    have hy : Ξ ≤ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ (bSet.pair x y ∈ᴮ embed) :=
      (le_inf (inf_le_left.trans (inf_le_left.trans (hEmbed.trans (iInf_le _ x))))
        (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans bv_imp_elim
    refine (le_inf le_rfl hy).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    apply le_iSup_of_le y
    exact le_inf (inf_le_right.trans inf_le_left) ((le_iSup_of_le j (le_inf
      (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (le_iSup_of_le x (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))))).trans le_sup_left)
  · exact le_iSup_of_le default (le_inf (inf_le_left.trans hD) ((le_inf inf_le_right bSet.bv_refl).trans le_sup_right))

theorem diffuseFallbackValue_single {Γ : B} {X atoms embed default s y z : bSet B} (n : ℕ)
    (hS : Γ ≤ bSet.is_func s) (hE : Γ ≤ bSet.is_func embed)
    (hy : Γ ≤ diffuseFallbackValue X atoms embed default s y n)
    (hz : Γ ≤ diffuseFallbackValue X atoms embed default s z n) : Γ ≤ y =ᴮ z := by
  let Cy := chosenDiffuseValue X atoms embed s y n
  let Cz := chosenDiffuseValue X atoms embed s z n
  let e := diffuseTrainingValue X atoms s n
  have h : Γ ≤ (Cy ⊔ (eᶜ ⊓ (y =ᴮ default))) ⊓ (Cz ⊔ (eᶜ ⊓ (z =ᴮ default))) := le_inf hy hz
  refine (le_inf le_rfl h).trans ?_
  simp only [inf_sup_left,inf_sup_right]
  apply sup_le
  · apply sup_le
    · let W := fun (p : Fin n) => diffuseCoordinateValue X atoms s p.val
      let A (j : Fin n) (c : bSet B) := firstLiveCoordinate W j ⊓
        ⨆ x : bSet B, diffuseInputAt X atoms s j.val x ⊓ (bSet.pair x c ∈ᴮ embed)
      change Γ ⊓ ((⨆ j : Fin n, A j y) ⊓ (⨆ k : Fin n, A k z)) ≤ _
      rw [iSup_inf_eq',inf_iSup_eq']
      apply iSup_le
      intro j
      rw [inf_iSup_eq',inf_iSup_eq']
      apply iSup_le
      intro k
      by_cases eIdx : j = k
      · subst k
        have hDist (c : bSet B) : A j c = ⨆ x : bSet B,
            firstLiveCoordinate W j ⊓ (diffuseInputAt X atoms s j.val x ⊓ (bSet.pair x c ∈ᴮ embed)) :=
          inf_iSup_eq'
        rw [hDist y,hDist z,iSup_inf_eq',inf_iSup_eq']
        apply iSup_le
        intro u
        rw [inf_iSup_eq',inf_iSup_eq']
        apply iSup_le
        intro v
        let Y₁ := firstLiveCoordinate W j ⊓ (diffuseInputAt X atoms s j.val u ⊓ (bSet.pair u y ∈ᴮ embed))
        let Z₁ := firstLiveCoordinate W j ⊓ (diffuseInputAt X atoms s j.val v ⊓ (bSet.pair v z ∈ᴮ embed))
        let Δ := Γ ⊓ (Y₁ ⊓ Z₁)
        change Δ ≤ _
        have hΓ : Δ ≤ Γ := inf_le_left
        have hY : Δ ≤ Y₁ := inf_le_right.trans inf_le_left
        have hZ : Δ ≤ Z₁ := inf_le_right.trans inf_le_right
        have hEq : Δ ≤ u =ᴮ v := bSet.eq_of_is_func_of_eq (hΓ.trans hS) bSet.bv_refl
          (hY.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
          (hZ.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
        exact bSet.eq_of_is_func_of_eq (hΓ.trans hE) hEq
          (hY.trans (inf_le_right.trans inf_le_right)) (hZ.trans (inf_le_right.trans inf_le_right))
      · exact ((le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
          (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans
          (firstLiveCoordinate_disjoint W eIdx)).trans bot_le
    · exact ((le_inf (inf_le_right.trans (inf_le_right.trans (chosenDiffuseValue_le_live X atoms embed s z n)))
        (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans_eq inf_compl_eq_bot).trans bot_le
  · apply sup_le
    · exact ((le_inf (inf_le_right.trans (inf_le_left.trans (chosenDiffuseValue_le_live X atoms embed s y n)))
        (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans_eq inf_compl_eq_bot).trans bot_le
    · exact bSet.bv_trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
        (bSet.bv_symm (inf_le_right.trans (inf_le_right.trans inf_le_right)))

def namedDiffuseFallbackGraph (S X Y atoms embed default : bSet B) (n : ℕ) : bSet B :=
  namedPairRelation S Y (fun s y => diffuseFallbackValue X atoms embed default s y n)

theorem namedDiffuseFallbackGraph_pair (S X Y atoms embed default : bSet B) (n : ℕ) (s y : bSet B) :
    (bSet.pair s y ∈ᴮ namedDiffuseFallbackGraph S X Y atoms embed default n) =
      ((s ∈ᴮ S) ⊓ (y ∈ᴮ Y)) ⊓ diffuseFallbackValue X atoms embed default s y n :=
  namedPairRelation_mem S Y _ (fun _ => diffuseFallbackValue_ext_training X atoms embed default _ n)
    (fun _ => diffuseFallbackValue_ext_label X atoms embed default _ n) s y

#print axioms diffuseFallbackValue_total
#print axioms diffuseFallbackValue_single
#print axioms namedDiffuseFallbackGraph_pair

end A4CH

