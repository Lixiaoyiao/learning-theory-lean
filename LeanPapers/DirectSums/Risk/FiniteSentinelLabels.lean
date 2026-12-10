import LeanPapers.DirectSums.Risk.FiniteLogFreeUpper

/-! A rejected label can be lifted to independent dummy tags without enlarging
the combinatorial dimensions of the comparator class. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

namespace SentinelLabels

variable {U V W : Type*}

def relabel (F : Set (U → V)) (e : V ↪ W) : Set (U → W) := (fun f => e ∘ f) '' F

theorem ds_atMost_relabel {F : Set (U → V)} [Nonempty V] (e : V ↪ W)
    {q d : ℕ} (hD : DS.AtMost F q d) : DS.AtMost (relabel F e) q d := by
  intro m hm
  obtain ⟨x,rows,C,hR⟩ := hm
  let back (a : Fin m → W) (i : Fin m) := Function.invFun e (a i)
  have he (a : Fin m → W) (ha : a ∈ rows) (i : Fin m) : e (back a i) = a i := by
    obtain ⟨_,⟨f,hf,rfl⟩,h⟩ := hR a ha
    change e (Function.invFun e (a i)) = a i
    have hi : a i = e (f (x i)) := h i
    rw [hi,Function.leftInverse_invFun e.injective]
  refine hD m ⟨x,rows.image back,⟨C.nonempty.image _,?_⟩,?_⟩
  · intro a ha i
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l,hl,hF⟩ := C.fiber b hb i
    refine ⟨back ∘ l,?_,fun t => ?_⟩
    · intro t s h
      apply hl
      funext j
      have h' : back (l t) j = back (l s) j := congrFun h j
      rw [← he (l t) (hF t).1 j,← he (l s) (hF s).1 j,h']
    · exact ⟨Finset.mem_image_of_mem _ (hF t).1,
        fun j hj => congrArg (Function.invFun e) ((hF t).2 j hj)⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,⟨f,hf,rfl⟩,h⟩ := hR b hb
    refine ⟨f,hf,fun i => ?_⟩
    change Function.invFun e (b i) = f (x i)
    rw [h i]
    exact Function.leftInverse_invFun e.injective _

theorem natarajan_atMost_relabel {F : Set (U → V)} [Nonempty V] (e : V ↪ W)
    {v : ℕ} (hN : natarajanAtMost F v) : natarajanAtMost (relabel F e) v := by
  intro m x hx
  obtain ⟨y,hY,hR⟩ := hx
  have he (i : Fin m) (b : Bool) : e (Function.invFun e (y i b)) = y i b := by
    obtain ⟨_,⟨f,_,rfl⟩,h⟩ := hR (fun _ => b)
    have hi : e (f (x i)) = y i b := h i
    rw [← hi,Function.leftInverse_invFun e.injective]
  refine hN m x ⟨fun i b => Function.invFun e (y i b),fun i h => hY i ?_,fun b => ?_⟩
  · exact (he i false).symm.trans ((congrArg e h).trans (he i true))
  · obtain ⟨_,⟨f,hf,rfl⟩,h⟩ := hR b
    refine ⟨f,hf,fun i => ?_⟩
    change f (x i) = Function.invFun e (y i (b i))
    have hi : e (f (x i)) = y i (b i) := h i
    rw [← hi]
    exact (Function.leftInverse_invFun e.injective _).symm

theorem expect_product {A B : Type*} [Fintype A] [Fintype B] (p : Law A) (q : Law B)
    (f : A × B → ℝ) : (p.prod q).expect f = p.expect (fun a => q.expect (fun b => f (a,b))) := by
  unfold Law.expect Law.prod
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc,Finset.mul_sum]

theorem expect_iid_pairs {A B : Type*} [Fintype A] [Fintype B] (p : Law A) (q : Law B)
    (n : ℕ) (F : (Fin n → A×B) → ℝ) :
    (Law.pi (fun _ : Fin n => p.prod q)).expect F =
      (Law.pi (fun _ : Fin n => p)).expect
        (fun s => (Law.pi (fun _ : Fin n => q)).expect (fun t => F (fun i => (s i,t i)))) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => A) (fun _ => B)
  unfold Law.expect
  calc
    _ = ∑ z : (Fin n → A)×(Fin n → B), ((∏ i, p.mass (z.1 i)) * ∏ i, q.mass (z.2 i)) * F (e.symm z) := by
      apply Fintype.sum_equiv e
      intro s
      rw [e.symm_apply_apply]
      change (∏ i, p.mass (s i).1 * q.mass (s i).2) * F s =
        ((∏ i, p.mass (s i).1) * ∏ i, q.mass (s i).2) * F s
      rw [Finset.prod_mul_distrib]
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [Law.pi, mul_assoc, Finset.mul_sum]; rfl

theorem expect_error {A : Type*} [Fintype A] (p : Law A) (y : A) :
    p.expect (fun a => error a y) = 1-p.mass y := by
  have he (a : A) : error a y = 1 - (if a = y then 1 else 0) := by
    by_cases h : a = y <;> simp [error,h]
  simp_rw [he]
  rw [Law.expect_sub,Law.expect_const]
  simp [Law.expect,mul_ite]

def tagPrior (K : ℕ) : Law (Fin (K+1)) where
  mass _ := ((K : ℝ)+1)⁻¹
  mass_nonneg _ := by positivity
  sum_mass := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    exact mul_inv_cancel₀ (by positivity)

def tagged (zero : V) (K : ℕ) (z : (U × V) × Fin (K+1)) :
    U × (V ⊕ Fin (K+1)) :=
  (z.1.1,if z.1.2 = zero then Sum.inr z.2 else Sum.inl z.1.2)

def reserveRow (zero : V) (z : U × V) : (U × Bool) × V :=
  ((z.1,decide (z.2 ≠ zero)),z.2)

def repair (zero : V) (fallback : U → V) (u : U) (v : V) : V :=
  if v = zero then fallback u else v

theorem repair_ne (zero : V) (fallback : U → V) (h : ∀ u, fallback u ≠ zero) (u : U) (v : V) :
    repair zero fallback u v ≠ zero := by
  by_cases hv : v = zero <;> simp [repair,hv,h u]

theorem repair_error_le (zero : V) (fallback : U → V) (u : U) (v w : V) (hw : w ≠ zero) :
    error (repair zero fallback u v) w ≤ error v w := by
  by_cases hv : v = zero
  · simpa [hv,error,Ne.symm hw] using error_le_one (repair zero fallback u v) w
  · simp [repair,hv]

def untag (zero : V) (fallback : U → V) {K : ℕ} (u : U) (y : V ⊕ Fin (K+1)) : V :=
  y.elim (repair zero fallback u) (fun _ => fallback u)

theorem untag_error_le {K : ℕ} (zero : V) (fallback : U → V)
    (z : U × V) (a : V ⊕ Fin (K+1)) :
    error (untag zero fallback z.1 a) z.2 ≤
      (tagPrior K).expect (fun r => error a (tagged zero K (z,r)).2) + ((K : ℝ)+1)⁻¹ := by
  have hpos : 0 ≤ ((K : ℝ)+1)⁻¹ := by positivity
  by_cases hz : z.2 = zero
  · cases a with
    | inl v =>
      have he : (fun r => error (Sum.inl v) (tagged zero K (z,r)).2) = fun _ => (1 : ℝ) := by
        funext r
        simp [tagged,hz,error]
      rw [he,Law.expect_const]
      exact (error_le_one _ _).trans (le_add_of_nonneg_right hpos)
    | inr k =>
      have he : (fun r => error (Sum.inr k) (tagged zero K (z,r)).2) = fun r => error r k := by
        funext r
        simp [tagged,hz,error,eq_comm]
      rw [he,expect_error,show (tagPrior K).mass k = ((K : ℝ)+1)⁻¹ from rfl,sub_add_cancel]
      exact error_le_one _ _
  · have he : (fun r => error a (tagged zero K (z,r)).2) = fun _ => error a (Sum.inl z.2) := by
      funext r
      simp [tagged,hz]
    rw [he,Law.expect_const]
    refine le_trans ?_ (le_add_of_nonneg_right hpos)
    cases a with
    | inl v =>
      simpa [untag,error] using repair_error_le zero fallback z.1 v z.2 hz
    | inr k =>
      simpa [error] using error_le_one (fallback z.1) z.2

theorem tagged_comparator_eq {K : ℕ} (zero : V) (f : U → V) (hf : ∀ u, f u ≠ zero)
    (z : U × V) (k : Fin (K+1)) :
    error (Sum.inl (f z.1)) (tagged zero K (z,k)).2 = error (f z.1) z.2 := by
  by_cases h : z.2 = zero <;> simp [tagged,h,error,hf]

end SentinelLabels
end LeanPapers.DirectSums.Risk
