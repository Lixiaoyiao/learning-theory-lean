import Juntas.ChecksDistance
import Juntas.SharedSample

/-! Conditioning on an arbitrary past event. The matrix A is reused.
Only its previously unseen columns are translated. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K N L D : Type} [Field K] [DecidableEq K] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L] {s : ℕ} (Z : N → L → K)
    {U : Finset N}

omit [DecidableEq K] [DecidableEq N] [Fintype L] [DecidableEq L] in
theorem syndrome_add (A C : N → D → K) :
    syndromeMatrix (A+C) Z = syndromeMatrix A Z + syndromeMatrix C Z := by
  ext
  simp [syndromeMatrix,applyRows,smul_add,sum_add_distrib]

omit [DecidableEq N] [DecidableEq L] in
theorem syndrome_exposed (hu : active Z ⊆ U) (R : (L → D → K) → Prop) :
    Exposed U (fun A => R (syndromeMatrix A Z)) := by
  intro A C h
  have he : syndromeMatrix C Z = 0 := by
    funext l
    change ∑ i, Z i l • C i = 0
    apply sum_eq_zero
    intro i _
    by_cases hi : Z i = 0
    · simp [hi]
    rw [h _ (hu (mem_active.mpr hi)),smul_zero]
  simp only [syndrome_add,he,add_zero]

theorem syndrome_fresh (h : Distant Z s)
    (hu : (active Z ∩ U).card < s) (y : L → D → K) :
    ∃ C : N → D → K, (∀ i ∈ U, C i = 0) ∧ ∀ A,
      syndromeMatrix (A+C) Z = syndromeMatrix A Z + y := by
  choose x hx using fun d => fresh_span h U hu (fun l => y l d)
  let C := fun i d => if i ∈ U then 0 else x d i
  have he : syndromeMatrix C Z = y := by
    funext l d
    have hh := congrFun (hx d) l
    simp only [generators,LinearMap.coe_mk,AddHom.coe_mk,sum_apply,ite_apply,
      Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at hh
    rw [← hh]
    simp [syndromeMatrix,applyRows,C,sum_apply,mul_ite,mul_comm]
  refine ⟨C,fun i hi => by funext d; simp [C,hi],fun A => ?_⟩
  rw [syndrome_add,he]

variable [Fintype D] [DecidableEq D] [Fintype K]

theorem conditional_hit {P : (N → D → K) → Prop} (hp : Exposed U P)
    (h : Distant Z s) (hu : (active Z ∩ U).card < s)
    {g : ℕ} (a : System K (L → D → K) g) (ha : Function.Surjective a.1) :
    (Law.uniform _).prob (fun A => P A ∧ systemTest a (syndromeMatrix A Z)) =
      (Law.uniform _).prob P * (1/(Fintype.card K:ℝ)^g) := by
  refine Eq.trans (uniform_fresh hp (fun A => syndromeMatrix A Z)
    (syndrome_fresh Z h hu) (systemTest a)) ?_
  rw [system_uniform a ha]

end Juntas.Decoding
