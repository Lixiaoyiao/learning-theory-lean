import LeanPapers.DirectSums.TotalVCCompressionReduction
import LeanPapers.DirectSums.Risk.MarginContraction
import Mathlib.Analysis.SpecificLimits.Normed

/-! A finite uniform approximation bound from binary trace growth. -/

namespace LeanPapers.DirectSums.Lists

open scoped BigOperators Topology
open Filter Risk

noncomputable section

set_option maxHeartbeats 600000

def bitValue (b : Bool) : ℝ := if b then 1 else 0

private def traceOn {A : Type} {n : ℕ} (F : Set (A → Bool)) (x : Fin n → A) :
    Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun w => ∃ f ∈ F, w = f ∘ x)

private theorem mem_traceOn {A : Type} {n : ℕ} {F : Set (A → Bool)} {x : Fin n → A}
    {w : Fin n → Bool} : w ∈ traceOn F x ↔ ∃ f ∈ F, w = f ∘ x := by
  classical
  simp [traceOn]

private theorem traceOn_card {A : Type} {n d : ℕ} {F : Set (A → Bool)}
    (hd : ∀ (m : ℕ) (x : Fin m → A), GraphShatters F x → m ≤ d) (x : Fin n → A) :
    (traceOn F x).card ≤ 3^d*(n+1)^d := by
  classical
  let S := Finset.univ.image x
  let m := S.card
  let e : Fin m ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let v : Fin m ↪ A := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let p (i : Fin n) := e.symm ⟨x i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hp (i) : v (p i) = x i := congrArg Subtype.val (e.apply_symm_apply _)
  have hNo : ¬CartesianShatters (totalPartial F) 2 (d+1) := by
    intro h
    obtain ⟨x,hx⟩ := graph_of_two_cartesian h
    have hh := hd _ _ hx
    omega
  have hW : (traceOn F v).card ≤ 3^d*(m+1)^d := by
    apply binary_trace_bound hNo
    intro w hw
    obtain ⟨f,hf,rfl⟩ := mem_traceOn.mp hw
    exact ⟨fun x => some (f x),⟨f,hf,rfl⟩,fun _ => rfl⟩
  have hincl : traceOn F x ⊆ (traceOn F v).image (fun r => r ∘ p) := by
    intro w hw
    obtain ⟨f,hf,rfl⟩ := mem_traceOn.mp hw
    refine Finset.mem_image.mpr ⟨(f ∘ v),mem_traceOn.mpr ⟨f,hf,rfl⟩,funext (fun i => ?_)⟩
    simp only [Function.comp_apply,hp]
  have hm : m ≤ n := Finset.card_image_le.trans_eq (by simp)
  exact ((Finset.card_le_card hincl).trans (Finset.card_image_le.trans hW)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hm) _))

private def plusSigned (s a : Bool) : ℕ :=
  if a then if s then 2 else 0 else 1

private def signedScore {n : ℕ} (w s : Fin n → Bool) : ℝ :=
  ∑ i, rademacherSign (s i) * bitValue (w i)

private theorem signedScore_le {n : ℕ} (w s : Fin n → Bool) :
    signedScore w s ≤ (n : ℝ) := by
  have hi (i : Fin n) : rademacherSign (s i) * bitValue (w i) ≤ (1 : ℝ) := by
    cases s i <;> cases w i <;> norm_num [rademacherSign,bitValue]
  exact (Finset.sum_le_sum (fun i _ => hi i)).trans_eq (by simp)

private theorem plusSigned_sum {n : ℕ} (w s : Fin n → Bool) :
    ((∑ i, plusSigned (s i) (w i) : ℕ) : ℝ) = (n : ℝ) + signedScore w s := by
  have he (i : Fin n) : (plusSigned (s i) (w i) : ℝ) =
      1 + rademacherSign (s i) * bitValue (w i) := by
    cases s i <;> cases w i <;> norm_num [plusSigned,rademacherSign,bitValue]
  simp only [Nat.cast_sum,he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,signedScore]

private def momentBase : ℝ := 33/32
private def momentBound : ℝ := (1+momentBase^2)/2
private def tailBase : ℝ := momentBound^32 / momentBase^33

private theorem tailBase_nonneg : 0 ≤ tailBase := by
  unfold tailBase momentBound momentBase
  positivity

private theorem tailBase_lt_one : tailBase < 1 := by
  norm_num [tailBase,momentBound,momentBase]

private theorem signedScore_tail (m : ℕ) (w : Fin (32*m) → Bool) :
    (Law.pi (fun _ : Fin (32*m) => fairBit)).eventMass
      (fun s => (m : ℝ) ≤ signedScore w s) ≤ tailBase^m := by
  classical
  let Q := Law.pi (fun _ : Fin (32*m) => fairBit)
  let score (s : Fin (32*m) → Bool) := ∑ i, plusSigned (s i) (w i)
  have hx : (1 : ℝ) ≤ momentBase := by norm_num [momentBase]
  have hx0 : 0 < momentBase := zero_lt_one.trans_le hx
  have hp (s : Fin (32*m) → Bool) :
    (if (m : ℝ) ≤ signedScore w s then (1 : ℝ) else 0) ≤
      momentBase^(score s)/momentBase^(33*m) := by
    split
    · rename_i h
      have he := plusSigned_sum w s
      have hs : (33*m : ℕ) ≤ score s := by
        apply (Nat.cast_le (α := ℝ)).mp
        change ((33*m : ℕ) : ℝ) ≤ ((∑ i, plusSigned (s i) (w i) : ℕ) : ℝ)
        rw [he]
        push_cast
        linarith
      exact (le_div_iff₀ (pow_pos hx0 _)).mpr (by
        simp only [one_mul]
        exact pow_le_pow_right₀ hx hs)
    · positivity
  have hmean : Q.expect (fun s => momentBase^(score s)) ≤ momentBound^(32*m) := by
    have he : Q.expect (fun s => momentBase^(score s)) =
        ∏ i, fairBit.expect (fun z => momentBase^plusSigned z (w i)) := by
      calc
        _ = Q.expect (fun s => ∏ i, momentBase ^ plusSigned (s i) (w i)) :=
          congrArg Q.expect (funext (fun s => (Finset.prod_pow_eq_pow_sum _ _ _).symm))
        _ = _ := Law.expect_pi (fun _ : Fin (32*m) => fairBit)
          (fun i z => momentBase ^ plusSigned z (w i))
    rw [he]
    calc
      _ ≤ ∏ _ : Fin (32*m), momentBound := by
        apply Finset.prod_le_prod
        · intro i _
          exact Law.expect_nonneg _ _ (fun _ => pow_nonneg hx0.le _)
        · intro i _
          rw [fairBit_expect]
          cases w i <;> norm_num [plusSigned,momentBound,momentBase]
      _ = _ := by simp
  have hb := Q.expect_mono hp
  rw [show Q.expect (fun s => momentBase ^ score s / momentBase ^ (33*m)) =
      Q.expect (fun s => momentBase ^ score s) / momentBase ^ (33*m) by
      simp only [div_eq_inv_mul,Law.expect_mul_left]] at hb
  apply hb.trans
  calc
    _ ≤ momentBound^(32*m)/momentBase^(33*m) := div_le_div_of_nonneg_right hmean (by positivity)
    _ = tailBase^m := by rw [tailBase,div_pow,pow_mul,pow_mul]

private def scoreMax {Θ : Type} [Fintype Θ] [Nonempty Θ] (f : Θ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

private theorem score_le_max {Θ : Type} [Fintype Θ] [Nonempty Θ] (f : Θ → ℝ) (i : Θ) :
    f i ≤ scoreMax f := Finset.le_sup' f (Finset.mem_univ _)

private theorem scoreMax_le {Θ : Type} [Fintype Θ] [Nonempty Θ] {f : Θ → ℝ} {v : ℝ}
    (h : ∀ i, f i ≤ v) : scoreMax f ≤ v :=
  Finset.sup'_le Finset.univ_nonempty _ (fun i _ => h i)

private theorem trace_sign_bound {A : Type} [Fintype A] {F : Set (A → Bool)}
    [Fintype ↥F] [Nonempty ↥F] {d : ℕ}
    (hd : ∀ (n : ℕ) (x : Fin n → A), GraphShatters F x → n ≤ d)
    (m : ℕ) (x : Fin (32*m) → A) :
    (Law.pi (fun _ : Fin (32*m) => fairBit)).expect (fun s =>
      scoreMax (fun f : ↥F => ∑ i, rademacherSign (s i) * bitValue (f.val (x i))))
    ≤ (m : ℝ) + (32*m : ℕ) * ((3 : ℝ)^d*((32*m : ℕ)+1)^d * tailBase^m) := by
  classical
  let Q := Law.pi (fun _ : Fin (32*m) => fairBit)
  let W := traceOn F x
  let indicator (w : ↥W) (s : Fin (32*m) → Bool) : ℝ :=
    if (m : ℝ) ≤ signedScore w.val s then 1 else 0
  have hsum : (∑ w : ↥W, Q.expect (indicator w)) ≤
      (3 : ℝ)^d*((32*m : ℕ)+1)^d * tailBase^m := by
    calc
      _ ≤ ∑ _ : ↥W, tailBase^m :=
        Finset.sum_le_sum (fun w _ => signedScore_tail m w.val)
      _ = (W.card : ℝ)*tailBase^m := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg tailBase_nonneg _)
        have hc : (W.card : ℝ) ≤ ((3^d*((32*m : ℕ)+1)^d : ℕ) : ℝ) :=
          (Nat.cast_le (α := ℝ)).mpr (traceOn_card hd x)
        simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using hc
  have hind (w : ↥W) (s : Fin (32*m) → Bool) : 0 ≤ indicator w s := by
    unfold indicator
    split <;> norm_num
  have hpoint (s : Fin (32*m) → Bool) :
      scoreMax (fun f : ↥F => ∑ i, rademacherSign (s i) * bitValue (f.val (x i))) ≤
        (m : ℝ) + (32*m : ℕ) * ∑ w : ↥W, indicator w s := by
    apply scoreMax_le
    intro f
    change signedScore (f.val ∘ x) s ≤ _
    by_cases hh : (m : ℝ) ≤ signedScore (f.val ∘ x) s
    · let w : ↥W := ⟨f.val ∘ x,mem_traceOn.mpr ⟨f.val,f.property,rfl⟩⟩
      have hw : indicator w s = 1 := if_pos hh
      have hwle : 1 ≤ ∑ w : ↥W, indicator w s :=
        hw ▸ Finset.single_le_sum (fun j _ => hind j s) (Finset.mem_univ w)
      have hmul := mul_le_mul_of_nonneg_left hwle (Nat.cast_nonneg (32*m) (α := ℝ))
      rw [mul_one] at hmul
      exact (signedScore_le (f.val ∘ x) s).trans
        (hmul.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    · exact (le_of_lt (lt_of_not_ge hh)).trans
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg (fun w _ => hind w s))))
  have he := Q.expect_mono hpoint
  rw [Law.expect_add,Law.expect_const,Law.expect_mul_left,Law.expect_sum] at he
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)) _)

private theorem exists_small_tail (d : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (3 : ℝ)^d*((32*m : ℕ)+1)^d*tailBase^m < 1/64 := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one d tailBase_nonneg tailBase_lt_one
  have ht' : Tendsto (fun m : ℕ => ((3:ℝ)^d*33^d)*((m:ℝ)^d*tailBase^m)) atTop (𝓝 0) := by
    simpa using ht.const_mul ((3:ℝ)^d*33^d)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht'.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/64)))
  let m := max 1 M
  have hm : 1 ≤ m := le_max_left _ _
  refine ⟨m,hm,?_⟩
  apply lt_of_le_of_lt _ (hM m (le_max_right _ _))
  have hmR : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have he : (((32*m : ℕ) : ℝ)+1) ≤ 33*(m:ℝ) := by push_cast; linarith
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (((32*m : ℕ) : ℝ)+1)) he d
  rw [mul_pow] at hp
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (pow_nonneg tailBase_nonneg _)).trans_eq (by ring)

/-- A sample size depending only on the finite binary graph dimension
allows simultaneous one-sided approximation under any finite law. -/
theorem exists_finiteVC_oneSided_approximation (d : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ (A : Type) [Fintype A] (p : Law A) (F : Set (A → Bool)),
      (∀ (m : ℕ) (x : Fin m → A), GraphShatters F x → m ≤ d) →
      ∃ s : Fin n → A, ∀ f ∈ F,
        (n : ℝ) * (p.expect (fun x => bitValue (f x))) - ∑ i, bitValue (f (s i)) < (n : ℝ)/8 := by
  classical
  obtain ⟨m,hm,hTail⟩ := exists_small_tail d
  let n := 32*m
  have hn : 0 < n := Nat.mul_pos (by decide) hm
  refine ⟨n,hn,fun A _ p F hd => ?_⟩
  have hAN : Nonempty A := by
    apply not_isEmpty_iff.mp
    intro h
    letI := h
    have he := p.sum_mass
    simp at he
  letI := hAN
  by_cases hF : F.Nonempty
  · let Θ := ↥F
    letI : Fintype Θ := Fintype.ofFinite Θ
    letI : Nonempty Θ := ⟨⟨hF.some,hF.some_mem⟩⟩
    let Q := Law.pi (fun _ : Fin n => p)
    let gap (s : Fin n → A) := scoreMax (fun f : Θ =>
      (n : ℝ)*p.expect (fun a => bitValue (f.val a)) - ∑ i, bitValue (f.val (s i)))
    let B : ℝ := (m : ℝ) + (n : ℝ)*((3:ℝ)^d*((32*m : ℕ)+1)^d*tailBase^m)
    have he : Q.expect gap ≤ 2*B := by
      have hSymm (N : ℕ) (hN : 0 < N)
          (hRad : ∀ x : Fin N → A,
            (Law.pi (fun _ : Fin N => fairBit)).expect (fun s =>
              scoreMax (fun f : Θ => ∑ i, rademacherSign (s i)*bitValue (f.val (x i)))) ≤ B) :
          (Law.pi (fun _ : Fin N => p)).expect (fun s =>
            scoreMax (fun f : Θ => (N : ℝ)*p.expect (fun a => bitValue (f.val a)) -
              ∑ i, bitValue (f.val (s i)))) ≤ 2*B := by
        cases N with
        | zero => omega
        | succ N =>
          simpa only [Nat.cast_succ] using
            finite_rademacher_symmetrization p (fun (f : Θ) a => bitValue (f.val a)) B hRad
      apply hSymm n hn
      intro x
      exact trace_sign_bound hd m x
    have ht : Q.expect gap < (n:ℝ)/8 := by
      apply he.trans_lt
      dsimp only [B,n]
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hnR : (0 : ℝ) < ((32*m : ℕ) : ℝ) := by exact_mod_cast hn
      calc
        _ < 2*((m : ℝ)+((32*m : ℕ) : ℝ)*(1/64)) := by
          gcongr
        _ < _ := by
          push_cast
          linarith

    have hGood : ∃ s, gap s < (n:ℝ)/8 := by
      by_contra! hNo
      have hl := Q.expect_mono hNo
      rw [Law.expect_const] at hl
      exact (not_le_of_gt ht) hl
    obtain ⟨s,hs⟩ := hGood
    exact ⟨s,fun f hf => (score_le_max _ (⟨f,hf⟩ : Θ)).trans_lt hs⟩
  · exact ⟨fun _ => Classical.arbitrary A,fun f hf => False.elim (hF ⟨f,hf⟩)⟩

end

end LeanPapers.DirectSums.Lists
