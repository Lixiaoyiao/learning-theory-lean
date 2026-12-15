import Juntas.RandomColumns
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Bounds

/-! Exact union bound for sparse linear relations in a random matrix. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding

variable {N K : Type} [Fintype N] [DecidableEq N] [Field K] [DecidableEq K]
def support (x : N → K) := univ.filter fun i => x i ≠ 0

omit [DecidableEq N] in
@[simp] theorem support_mem {x : N → K} {i : N} : i ∈ support x ↔ x i ≠ 0 := by simp [support]

omit [DecidableEq N] in
theorem supp_nonempty {x : N → K} (hx : x ≠ 0) : (support x).Nonempty := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact ⟨i,support_mem.mpr hi⟩

abbrev Codes (N K : Type) [Fintype N] [Field K] (j : ℕ) :=
  Σ S : ↥(powersetCard j (univ : Finset N)), (↥S.val → {v : K // v ≠ 0})

def unpackCode {j : ℕ} (p : Codes N K j) (i : N) : K :=
  if h : i ∈ p.1.val then (p.2 ⟨i,h⟩).1 else 0

theorem pack_code (x : N → K) : ∃ p : Codes N K (support x).card, unpackCode p = x := by
  let s : ↥(powersetCard (support x).card (univ : Finset N)) :=
    ⟨support x,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  let p : Codes N K (support x).card := ⟨s, fun i => ⟨x i.val,support_mem.mp i.property⟩⟩
  refine ⟨p,?_⟩
  funext i
  by_cases hi : i ∈ support x
  · simp [unpackCode,p,s,show x i ≠ 0 from support_mem.mp hi]
  have hz : x i = 0 := by simpa using hi
  simp [unpackCode,p,s,hz]

omit [DecidableEq K] in
theorem unpack_ne_zero {j : ℕ} (hj : 0 < j) (p : Codes N K j) :
    unpackCode p ≠ 0 := by
  have h := (mem_powersetCard.mp p.1.property).2
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < p.1.val.card by omega)
  intro he
  have hh := congrFun he i
  rw [unpackCode,dif_pos hi] at hh
  exact (p.2 ⟨i,hi⟩).property hh

variable [Fintype K]
theorem codes_size (j : ℕ) : Fintype.card (Codes N K j) =
    (Fintype.card N).choose j * (Fintype.card K - 1)^j := by
  unfold Codes
  rw [Fintype.card_sigma]
  have h₀ : Fintype.card {v : K // v ≠ 0} = Fintype.card K - 1 := by
    rw [Fintype.card_subtype_compl (fun v : K => v = 0)]
    simp
  have he (s : ↥(powersetCard j (univ : Finset N))) :
      Fintype.card (↥s.val → {v : K // v ≠ 0}) = (Fintype.card K-1)^j := by
    rw [Fintype.card_fun,h₀,Fintype.card_coe,(mem_powersetCard.mp s.property).2]
  simp_rw [he]
  rw [sum_const,card_univ,Fintype.card_coe,card_powersetCard,card_univ,smul_eq_mul]

variable {G : Type} [AddCommGroup G] [Module K G] [Fintype G]
def NoRelation (K : Type) [Field K] [DecidableEq K] [Module K G]
    (A : N → G) (t : ℕ) :=
  ∀ x : N → K, (support x).card ≤ t → applyRows A x = 0 → x = 0

def relationCount (n Q t : ℕ) :=
  ∑ j ∈ Icc 1 t, n.choose j * (Q-1)^j

theorem random_independence (t : ℕ) :
    (Law.uniform (N → G)).prob (fun A => ¬ NoRelation K A t) ≤
      (relationCount (Fintype.card N) (Fintype.card K) t:ℝ) / (Fintype.card G:ℝ) := by
  let P (j) (A : N → G) := ∃ p : Codes N K j, applyRows A (unpackCode p) = 0
  let μ := Law.uniform (N → G)
  have h₁ (j) (hj : j ∈ Icc 1 t) :
      μ.prob (P j) ≤ ((Fintype.card N).choose j * (Fintype.card K-1)^j : ℕ)/(Fintype.card G:ℝ) := by
    refine le_trans (μ.prob_union (fun A p => applyRows A (unpackCode (j := j) (K := K) p) = 0)) ?_
    have he (p : Codes N K j) : μ.prob (fun A => applyRows A (unpackCode p) = 0) =
        1/(Fintype.card G:ℝ) := relation_probability _ (unpack_ne_zero (mem_Icc.mp hj).1 p) _
    simp_rw [he]
    rw [sum_const,card_univ,codes_size,nsmul_eq_mul,mul_one_div]
  have h₂ : μ.prob (fun A => ∃ j ∈ Icc 1 t, P j A) ≤ ∑ j ∈ Icc 1 t, μ.prob (P j) := by
    refine le_trans (μ.prob_mono (Q := fun A => ∃ j : ↥(Icc 1 t), P j A) ?_) ?_
    · rintro A ⟨j,hj,ha⟩; exact ⟨⟨j,hj⟩,ha⟩
    refine (μ.prob_union _).trans_eq ?_
    exact sum_attach (Icc 1 t) (fun j => μ.prob (P j))
  refine le_trans (μ.prob_mono ?_) (h₂.trans ((sum_le_sum h₁).trans_eq ?_))
  · intro A hA
    unfold NoRelation at hA
    push Not at hA
    obtain ⟨x,hx,he,hn⟩ := hA
    obtain ⟨p,hp⟩ := pack_code x
    exact ⟨_,mem_Icc.mpr ⟨card_pos.mpr (supp_nonempty hn),hx⟩,p,by rw [hp,he]⟩
  rw [← sum_div,relationCount,Nat.cast_sum]

theorem relation_bound (n Q t : ℕ) :
    relationCount n Q t ≤ t * ((n+1)*Q)^t := by
  by_cases hQ : Q = 0
  · subst Q
    have he (j : ℕ) (hj : j ∈ Icc 1 t) : n.choose j * (0-1)^j = 0 := by
      have ht := (mem_Icc.mp hj).1
      rw [Nat.zero_sub,zero_pow (by omega : j ≠ 0),mul_zero]
    rw [relationCount,sum_eq_zero he]; exact Nat.zero_le _
  unfold relationCount
  calc
    _ ≤ ∑ _j ∈ Icc 1 t, ((n+1)*Q)^t := by
      apply sum_le_sum
      intro j hj
      have hh := Nat.mul_le_mul (Nat.choose_le_pow n j) (Nat.pow_le_pow_left (Nat.sub_le Q 1) j)
      refine hh.trans ?_
      rw [← mul_pow]
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right Q (Nat.le_succ n)) j).trans
        (Nat.pow_le_pow_right (by positivity : 0 < (n+1)*Q) (mem_Icc.mp hj).2)
    _ = _ := by simp [Nat.card_Icc]

end Juntas.Decoding
