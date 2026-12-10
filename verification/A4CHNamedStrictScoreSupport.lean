import A4CHNamedHahnExistence
import A4CHNamedHahnScale

/-! Strict threshold supports are the union of weak Hahn-positive sets
at checked thresholds decreasing to the target threshold. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedScoreThreshold (θ : ℚ) (n : ℕ) : ℚ := θ + (1-θ)*(1/2:ℚ)^(n+1)

theorem namedScoreThreshold_gt {θ : ℚ} (hθ : θ < 1) (n : ℕ) :
    θ < namedScoreThreshold θ n := by
  unfold namedScoreThreshold
  have : 0 < (1-θ)*(1/2:ℚ)^(n+1) := mul_pos (sub_pos.mpr hθ) (by positivity)
  linarith

theorem namedScoreThreshold_le_one {θ : ℚ} (hθ : θ < 1) (n : ℕ) :
    namedScoreThreshold θ n ≤ 1 := by
  unfold namedScoreThreshold
  have h := mul_le_mul_of_nonneg_left (pow_le_one₀ (show (0:ℚ) ≤ 1/2 by norm_num)
    (by norm_num) (n := n+1)) (sub_nonneg.mpr hθ.le)
  linarith

theorem namedScoreThreshold_approaches {θ r : ℚ} (hθ : θ < 1) (hr : θ < r) :
    ∃ n : ℕ, namedScoreThreshold θ n < r := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hr) (sub_pos.mpr hθ))
    (show (1/2:ℚ) < 1 by norm_num)
  refine ⟨n,?_⟩
  have h' : (1/2:ℚ)^n * (1-θ) < r-θ := (lt_div_iff₀ (sub_pos.mpr hθ)).mp hn
  have h'' : (1/2:ℚ)^(n+1) ≤ (1/2:ℚ)^n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  have h''': (1-θ)*(1/2:ℚ)^(n+1) ≤ (1-θ)*(1/2:ℚ)^n :=
    mul_le_mul_of_nonneg_left h'' (sub_nonneg.mpr hθ.le)
  unfold namedScoreThreshold
  linarith

/-- The actual countable measurable layers retain their exact inequalities
on every measurable subevent. -/
structure NamedStrictScoreLayers (G : B) (X σ : bSet B)
    (charge law : bSet B → bSet B) (θ : ℚ) where
  layer : ℕ → bSet B
  measurable : ∀ n, G ≤ layer n ∈ᴮ σ
  positive : ∀ n (U : bSet B), ((G ⊓ (U ∈ᴮ σ)) ⊓ (U ⊆ᴮ layer n)) ≤
    scaleCut (namedScoreThreshold θ n) (law U) ⊆ᴮ charge U
  negative : ∀ n (U : bSet B), ((G ⊓ (U ∈ᴮ σ)) ⊓ (U ⊆ᴮ namedRelativeComplement X (layer n))) ≤
    charge U ⊆ᴮ scaleCut (namedScoreThreshold θ n) (law U)

namespace NamedStrictScoreLayers

def support {G : B} {X σ : bSet B} {charge law : bSet B → bSet B} {θ : ℚ}
    (H : NamedStrictScoreLayers G X σ charge law θ) : bSet B :=
  namedIndexedUnion H.layer

theorem support_measurable {G : B} {X σ : bSet B} {charge law : bSet B → bSet B} {θ : ℚ}
    (H : NamedStrictScoreLayers G X σ charge law θ) (hS : G ≤ sigmaFamilyValue X σ) :
    G ≤ H.support ∈ᴮ σ := namedIndexedUnion_sigma H.layer hS H.measurable

private theorem outside_support_subset {G D : B} {X σ U : bSet B}
    {charge law : bSet B → bSet B} {θ : ℚ}
    (H : NamedStrictScoreLayers G X σ charge law θ) (n : ℕ)
    (hU : D ≤ U ⊆ᴮ namedRelativeComplement X H.support) :
    D ≤ U ⊆ᴮ namedRelativeComplement X (H.layer n) := by
  apply namedEvent_subset_of_mem
  intro z
  have hAt := bSet.mem_of_mem_subset (inf_le_left.trans hU)
    (inf_le_right : D ⊓ (z ∈ᴮ U) ≤ z ∈ᴮ U)
  rw [namedRelativeComplement_mem] at hAt ⊢
  have he : (z ∈ᴮ H.layer n) ≤ z ∈ᴮ H.support := by
    rw [support,namedIndexedUnion_mem]
    exact le_iSup (fun n => z ∈ᴮ H.layer n) n
  exact le_inf (hAt.trans inf_le_left) (hAt.trans (inf_le_right.trans (compl_le_compl he)))

/-- The complement of a strict threshold support has exact score at most
θ times its law, on every measurable part of that complement. -/
theorem negative_on_complement {G : B} {X σ : bSet B} {charge law : bSet B → bSet B} {θ : ℚ}
    (H : NamedStrictScoreLayers G X σ charge law θ)
    (hC : NamedBoundedCutCharge G σ charge) (hL : NamedBoundedCutCharge G σ law)
    (hθ : 0 < θ) (hθ₁ : θ < 1) (U : bSet B) :
    ((G ⊓ (U ∈ᴮ σ)) ⊓ (U ⊆ᴮ namedRelativeComplement X H.support)) ≤
      charge U ⊆ᴮ scaleCut θ (law U) := by
  let D := (G ⊓ (U ∈ᴮ σ)) ⊓ (U ⊆ᴮ namedRelativeComplement X H.support)
  have hD : D ≤ G ⊓ (U ∈ᴮ σ) := inf_le_left
  have hA := hD.trans (hC.typed U)
  have hM := hD.trans (hL.typed U)
  have hRef := scaleCut_typed θ hM
  apply namedCutSlackLE_of_arbitrarily_small hA hRef
  intro ε hε
  obtain ⟨n,hn⟩ := namedScoreThreshold_approaches hθ₁ (show θ < θ+ε by linarith)
  let t := namedScoreThreshold θ n
  let d := t-θ
  have ht : θ < t := namedScoreThreshold_gt hθ₁ n
  have hd : 0 < d := sub_pos.mpr ht
  have hde : d ≤ ε := by dsimp [d,t]; linarith
  have hComp : D ≤ U ⊆ᴮ namedRelativeComplement X (H.layer n) :=
    H.outside_support_subset n (show D ≤ U ⊆ᴮ namedRelativeComplement X H.support from inf_le_right)
  have hCut : D ≤ charge U ⊆ᴮ scaleCut t (law U) := (le_inf hD hComp).trans (H.negative n U)
  have hEq := scaleCut_add_scalar θ d hθ.le hd.le hM
  have hSum : θ+d = t := by dsimp [d]; ring
  rw [hSum] at hEq
  have hUpperD : D ≤ scaleCut d (law U) ⊆ᴮ checkedCut ε := by
    have he : D ≤ scaleCut d (checkedCut 1) =ᴮ checkedCut d := by
      simpa only [mul_one] using (le_top.trans (scaleCut_checked d 1 hd.le) : D ≤ _)
    have hx : D ≤ scaleCut d (law U) ⊆ᴮ checkedCut d :=
      bSet.bv_rw'' he (namedScaleCut_mono d hd (hD.trans (hL.bounded U))) bSet.B_ext_subset_right
    exact (le_inf hx (le_top.trans (namedCheckedCut_mono d ε hde))).trans bSet.subset_trans
  have ha : D ≤ charge U ⊆ᴮ addCut (scaleCut θ (law U)) (checkedCut ε) := by
    have hx : D ≤ charge U ⊆ᴮ addCut (scaleCut θ (law U)) (scaleCut d (law U)) :=
      bSet.bv_rw'' hEq hCut bSet.B_ext_subset_right
    exact (le_inf hx (addCut_subset_mono bSet.subset_self hUpperD)).trans bSet.subset_trans
  intro q
  have hAt := bSet.mem_of_mem_subset (inf_le_left.trans ha)
    (inf_le_right : D ⊓ (rationalTag q ∈ᴮ charge U) ≤ rationalTag q ∈ᴮ charge U)
  rw [addCut_mem] at hAt
  refine (le_inf le_rfl hAt).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro ab
  rw [checkedCut_mem]
  by_cases hb : ab.val.2 < ε
  · rw [if_pos hb]
    exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans
      (cut_down hRef (show q-ε < ab.val.1 by linarith [ab.property]))
  · rw [if_neg hb,inf_bot_eq,inf_bot_eq]
    exact bot_le

end NamedStrictScoreLayers

/-- Construct every checked threshold layer of the strict high-score set
from countably additive charge and law on the same named sigma algebra. -/
theorem exists_named_strict_score_layers {G : B} {X σ : bSet B}
    (charge law : bSet B → bSet B) (θ : ℚ)
    (hS : G ≤ sigmaFamilyValue X σ)
    (hC : NamedCountablyAdditiveCutCharge G σ charge)
    (hL : NamedCountablyAdditiveCutCharge G σ law)
    (hθ : 0 < θ) (hθ₁ : θ < 1) :
    Nonempty (NamedStrictScoreLayers G X σ charge law θ) := by
  have hAt (n : ℕ) := exists_named_hahn_event charge
    (fun U => scaleCut (namedScoreThreshold θ n) (law U)) hS hC
    (hL.scale (namedScoreThreshold θ n) (hθ.trans (namedScoreThreshold_gt hθ₁ n))
      (namedScoreThreshold_le_one hθ₁ n))
  choose H hH hs using hAt
  exact ⟨⟨H,hH,fun n U => (hs n U).1,fun n U => (hs n U).2⟩⟩

#print axioms NamedStrictScoreLayers.negative_on_complement
#print axioms exists_named_strict_score_layers
end A4CH

