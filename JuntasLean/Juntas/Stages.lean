import Juntas.Wrapped
import Juntas.Coordinate

/-! Hybrid over columns. Selected coordinates absorb a difference
into the response noise. Others contribute only the sum. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Gaussian
variable {q : ℕ} [NeZero q] {U : ℝ} (hu : 0 < U)

def pairRaw (q : ℕ) [NeZero q] :=
  ((wrap hu q).prodLaw (wrap hu q)).map (fun z => (z.1+z.2,z.1-z.2))
def pairIdeal (q : ℕ) [NeZero q] :=
  (wrap (show 0 < 2*U by positivity) q).map (fun x => (x,(0:ZMod q)))

def wide (U : ℝ) (k : ℕ) := (2*k+1)*U
include hu in
theorem wide_le (k : ℕ) : U ≤ wide U k := by
  unfold wide
  nlinarith [Nat.cast_nonneg (α := ℝ) k]
include hu in
theorem wide_pos (k : ℕ) : 0 < wide U k := hu.trans_le (wide_le hu k)
theorem wide_succ (k : ℕ) : wide U (k+1) = 2*U + wide U k := by
  unfold wide; push_cast; ring

variable {J : Type} [Fintype J] [DecidableEq J]
def stages (T : Finset J) (q : ℕ) [NeZero q] (j : J) :=
  if j ∈ T then pairIdeal hu q else pairRaw hu q

def combine (S : Finset J) (z : J → ZMod q × ZMod q) (y : ZMod q) :=
  ((fun j => (z j).1), (∑ j ∈ S, (z j).2) + y)

def hybridNoise (q : ℕ) [NeZero q] (S T : Finset J) :=
  ((Law.piLaw (stages hu T q)).prodLaw (wrap (wide_pos hu (T ∩ S).card) q)).map
    fun z => combine S z.1 z.2

omit [NeZero q] [Fintype J] in
theorem update_selected (S : Finset J) {i : J} (hi : i ∈ S)
    (z : J → ZMod q × ZMod q) (x y h : ZMod q) :
    combine S (Function.update z i (x,y)) h =
      combine S (Function.update z i (x,0)) (y+h) := by
  apply Prod.ext
  · funext j
    by_cases hh : j = i
    · subst j; simp [combine]
    simp [combine,hh]
  simp only [combine]
  rw [← add_sum_erase S _ hi,← add_sum_erase S (fun j => (Function.update z i (x,0) j).2) hi]
  have he : (∑ j ∈ S.erase i, (Function.update z i (x,y) j).2) =
      ∑ j ∈ S.erase i, (Function.update z i (x,0) j).2 := by
    apply sum_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  rw [he,Function.update_self,Function.update_self]
  dsimp only
  abel

omit [NeZero q] [Fintype J] in
theorem update_unselected (S : Finset J) {i : J} (hi : i ∉ S)
    (z : J → ZMod q × ZMod q) (x y h : ZMod q) :
    combine S (Function.update z i (x,y)) h =
      combine S (Function.update z i (x,0)) h := by
  apply Prod.ext
  · funext j
    by_cases hh : j = i
    · subst j; simp [combine]
    simp [combine,hh]
  simp only [combine]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hh : j ≠ i := fun h => hi (h ▸ hj)
  simp [hh]

theorem stage_step (hU : 6 ≤ U) (S T : Finset J) {i : J} (hi : i ∉ T) :
    Close (cost U) (hybridNoise hu q S T) (hybridNoise hu q S (insert i T)) := by
  intro g hg
  let μ := stages hu T q
  let ν := stages hu (insert i T) q
  have he (j) (hj : j ≠ i) : μ j = ν j := by simp [μ,ν,stages,hj]
  rw [hybridNoise,hybridNoise,Law.mean_map,Law.mean_map,Law.mean_prodLaw,Law.mean_prodLaw]
  rw [Law.coordinate μ ν i he, Law.resample μ i]
  apply Law.mean_abs_diff
  intro z
  have hm : μ i = pairRaw hu q := by simp [μ,stages,hi]
  have hn : ν i = pairIdeal hu q := by simp [ν,stages]
  simp only [hm,hn,pairIdeal,pairRaw,Law.mean_map,Law.mean_prodLaw]
  let f (x y : ZMod q) := g (combine S (Function.update z i (x,0)) y)
  have ht (x) : Test (f x) := fun _ => hg _
  by_cases hs : i ∈ S
  · have hc : (insert i T ∩ S).card = (T ∩ S).card+1 := by
      rw [insert_inter_of_mem hs,card_insert_of_notMem (by simp [hi])]
    have hw : wrap (wide_pos hu (insert i T ∩ S).card) q =
        wrap (add_pos (show 0 < 2*U by positivity) (wide_pos hu (T ∩ S).card)) q := by
      congr 1
      rw [hc,wide_succ]
    rw [hw]
    simp_rw [fun a b h => update_selected S hs z (a+b) (a-b) h]
    have hdone := wrapped_selected hu (wide_pos hu (T ∩ S).card) hU (wide_le hu (T ∩ S).card)
      (g := f) ht
    exact hdone
  · have he' : insert i T ∩ S = T ∩ S := insert_inter_of_notMem hs
    simp only [he']
    simp_rw [fun a b h => update_unselected S hs z (a+b) (a-b) h]
    exact wrapped_unselected hu hU (f := fun a => (wrap (wide_pos hu (T ∩ S).card) q).mean (f a))
      (fun a => Law.test_mean _ (ht a))

theorem stages_distance (hU : 6 ≤ U) (S T : Finset J) :
    Close (T.card * cost U) (hybridNoise hu q S ∅) (hybridNoise hu q S T) := by
  induction T using Finset.induction_on with
  | empty =>
    simpa using Close.refl (hybridNoise hu q S ∅) (le_refl (0:ℝ))
  | insert i T hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ih.trans (stage_step hu hU S T hi)


def independent (q : ℕ) [NeZero q] (J : Type) [Fintype J] [DecidableEq J] (k : ℕ) :=
  (Law.piLaw (fun _ : J => wrap (show 0 < 2*U by positivity) q)).prodLaw (wrap (wide_pos hu k) q)

def splitNoise (q : ℕ) [NeZero q] (S : Finset J) :=
  let W := Law.piLaw (fun _ : J => wrap hu q)
  ((W.prodLaw W).prodLaw (wrap hu q)).map fun z =>
    (z.1.1 + z.1.2, (∑ j ∈ S, (z.1.1 j - z.1.2 j)) + z.2)

theorem final_stage (S : Finset J) :
    hybridNoise hu q S univ = independent hu q J S.card := by
  have h : stages hu univ q = (fun _ : J => pairIdeal hu q) := by funext j; simp [stages]
  let μ := wrap (show 0 < 2*U by positivity) q
  have hπ : Law.piLaw (fun _ : J => pairIdeal hu q) =
      (Law.piLaw fun _ : J => μ).map (fun z j => (z j,(0:ZMod q))) :=
    (Law.pi_map (fun _ : J => μ) (fun _ a => (a,(0:ZMod q)))).symm
  apply Law.ext_mean
  intro g
  rw [hybridNoise,h,hπ,Law.mean_map,Law.mean_prodLaw,Law.mean_map,independent,Law.mean_prodLaw]
  simp only [univ_inter,combine,sum_const_zero,zero_add]
  rfl

theorem first_stage (S : Finset J) :
    hybridNoise hu q S ∅ = splitNoise hu q S := by
  let μ := wrap hu q
  have h : stages hu (∅ : Finset J) q = (fun _ => pairRaw hu q) := by funext j; simp [stages]
  have hπ : Law.piLaw (fun _ : J => pairRaw hu q) =
      (Law.piLaw fun _ : J => μ.prodLaw μ).map (fun z j => ((z j).1+(z j).2,(z j).1-(z j).2)) :=
    (Law.pi_map (fun _ : J => μ.prodLaw μ) (fun _ a => (a.1+a.2,a.1-a.2))).symm
  have hw : wrap (wide_pos hu ((∅ : Finset J) ∩ S).card) q = μ := by
    unfold μ
    congr 1
    simp [wide]
  apply Law.ext_mean
  intro g
  rw [hybridNoise,h,hπ,Law.pi_prod (fun _ : J => μ) (fun _ => μ),hw,Law.mean_map,Law.mean_prodLaw,Law.mean_map,Law.mean_map]
  unfold splitNoise
  conv_rhs => rw [Law.mean_map,Law.mean_prodLaw]
  rfl

theorem split_noise_distance (hU : 6 ≤ U) (S : Finset J) :
    Close (Fintype.card J * cost U) (splitNoise hu q S) (independent hu q J S.card) := by
  have h := stages_distance (q := q) hu hU S univ
  rwa [card_univ,first_stage,final_stage] at h

end Juntas.Gaussian
