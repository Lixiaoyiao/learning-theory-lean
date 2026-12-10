import LeanPapers.DirectSums.Risk.CountableLogFreeLower

/-! The anchored product class in the exact equal-curve separation. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- The `r`-fold product of the anchored one-point class over natural-number labels. -/
def anchoredNatProduct (r : ℕ) : Set ((Fin r → Bool) → (Fin r → ℕ)) :=
  Set.range (fun (θ : Fin r → ℕ) (x : Fin r → Bool) (j : Fin r) => if x j then θ j else 0)

private def anchoredProductBasis {r : ℕ} (i : Fin r) (j : Fin r) : Bool := decide (i = j)

private def anchoredProductBitLabel {r : ℕ} (i : Fin r) (b : Bool) (j : Fin r) : ℕ :=
  if i = j then b.toNat else 0

private theorem anchoredProductBitLabel_inj {r : ℕ} (i : Fin r) : Function.Injective (anchoredProductBitLabel i) := by
  intro a b he
  have h := congrFun he i
  cases a <;> cases b <;> simp_all [anchoredProductBitLabel]

private theorem anchoredProduct_basis_realized {r : ℕ} (s : Fin r → Bool) :
    ∃ f ∈ anchoredNatProduct r, ∀ i, f (anchoredProductBasis i) = anchoredProductBitLabel i (s i) := by
  let θ (i : Fin r) := (s i).toNat
  refine ⟨fun x j => if x j then θ j else 0, ⟨θ,rfl⟩, fun i => ?_⟩
  funext j
  by_cases h : i = j
  · subst j
    simp [anchoredProductBasis,anchoredProductBitLabel,θ]
  · simp [anchoredProductBasis,anchoredProductBitLabel,h]

private theorem anchoredProduct_hasWitness {r : ℕ} : DS.HasDim (anchoredNatProduct r) 1 r := by
  let row (s : Fin r → Bool) (i : Fin r) := anchoredProductBitLabel i (s i)
  let C := Finset.univ.image row
  have hrow (s : Fin r → Bool) : row s ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ s)
  have hinj : Function.Injective row := fun a b h => funext (fun i => anchoredProductBitLabel_inj i (congrFun h i))
  have hx : Function.Injective (anchoredProductBasis (r := r)) := by
    intro i j h
    have h' := congrFun h j
    simpa [anchoredProductBasis] using h'
  refine ⟨⟨anchoredProductBasis,hx⟩, C, ⟨⟨row (fun _ => false),hrow _⟩,?_⟩,?_⟩
  · intro a ha i
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ha
    let u (k : Fin 2) := Function.update s i (decide (k = 0))
    have hu : Function.Injective u := by
      intro a b he
      have h := congrFun he i
      by_cases ha : a = 0 <;> by_cases hb : b = 0
      · exact ha.trans hb.symm
      · simp [u,ha,hb] at h
      · simp [u,ha,hb] at h
      · have ha' : a.val ≠ 0 := fun he => ha (Fin.ext he)
        have hb' : b.val ≠ 0 := fun he => hb (Fin.ext he)
        exact Fin.ext (by omega)
    refine ⟨row ∘ u, hinj.comp hu, fun k => ⟨hrow _, fun j hj => ?_⟩⟩
    simp [row,u,Function.update_of_ne hj]
  · intro a ha
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f,hf,hfit⟩ := anchoredProduct_basis_realized s
    exact ⟨f,hf,fun i => (hfit i).symm⟩

private theorem anchoredProduct_uniqueActive {r m : ℕ} (x : Fin m → Fin r → Bool) (i : Fin m)
    {f g : (Fin r → Bool) → (Fin r → ℕ)} (hf : f ∈ anchoredNatProduct r) (hg : g ∈ anchoredNatProduct r)
    (hi : f (x i) ≠ g (x i)) (hoff : ∀ k ≠ i, f (x k) = g (x k)) :
    ∃ j, x i j = true ∧ ∀ k ≠ i, x k j = false := by
  obtain ⟨θ,rfl⟩ := hf
  obtain ⟨φ,rfl⟩ := hg
  have hj : ∃ j, (if x i j then θ j else 0) ≠ (if x i j then φ j else 0) := by
    by_contra! h
    exact hi (funext h)
  obtain ⟨j,hj⟩ := hj
  cases hi' : x i j with
  | false => simp [hi'] at hj
  | true =>
    refine ⟨j,hi',fun k hk => ?_⟩
    cases hk' : x k j with
    | false => rfl
    | true =>
      have h := congrFun (hoff k hk) j
      simp only [hi', if_true] at hj
      simp only [hk', if_true] at h
      exact (hj h).elim

private theorem length_le_of_uniqueActive {r m : ℕ} (x : Fin m → Fin r → Bool)
    (h : ∀ i, ∃ j, x i j = true ∧ ∀ k ≠ i, x k j = false) : m ≤ r := by
  choose j hown hoff using h
  have hi : Function.Injective j := by
    intro a b he
    by_contra hn
    have hb := hoff a b (Ne.symm hn)
    rw [he,hown] at hb
    contradiction
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective j hi

/-- The anchored product has exactly `r` ordinary DS directions. -/
theorem anchoredNatProduct_ds_exact (r : ℕ) : DS.Exact (anchoredNatProduct r) 1 r := by
  refine ⟨anchoredProduct_hasWitness,fun m hm => ?_⟩
  obtain ⟨x,S,hS,hreal⟩ := hm
  apply length_le_of_uniqueActive x
  intro i
  obtain ⟨a,ha⟩ := hS.nonempty
  obtain ⟨e,hinj,he⟩ := hS.fiber a ha i
  obtain ⟨f,hf,hfa⟩ := hreal (e 0) (he 0).1
  obtain ⟨g,hg,hga⟩ := hreal (e 1) (he 1).1
  have hoff (k : Fin m) (hk : k ≠ i) : f (x k) = g (x k) :=
    (hfa k).symm.trans (((he 0).2 k hk).trans (((he 1).2 k hk).symm.trans (hga k)))
  have hne : f (x i) ≠ g (x i) := by
    intro h
    have hi := (hfa i).trans (h.trans (hga i).symm)
    have hs : DS.SameOff i (e 0) (e 1) := fun k hk => ((he 0).2 k hk).trans ((he 1).2 k hk).symm
    exact (by decide : (0 : Fin 2) ≠ 1) (hinj (DS.eq_of_sameOff_of_eq hs hi))
  exact anchoredProduct_uniqueActive x i hf hg hne hoff

/-- The anchored product's Natarajan dimension is also exactly `r`. -/
theorem anchoredNatProduct_natarajan_exact (r : ℕ) : HasNatarajanDim (anchoredNatProduct r) r := by
  refine ⟨⟨anchoredProductBasis,anchoredProductBitLabel,fun i h =>
    (by decide : false ≠ true) (anchoredProductBitLabel_inj i h),anchoredProduct_basis_realized⟩,?_⟩
  intro m x hx
  obtain ⟨lab,hne,hreal⟩ := hx
  apply length_le_of_uniqueActive x
  intro i
  obtain ⟨f,hf,hfit⟩ := hreal (fun _ => false)
  obtain ⟨g,hg,hgit⟩ := hreal (fun j => decide (j = i))
  apply anchoredProduct_uniqueActive x i hf hg
  · rw [hfit, hgit, decide_eq_true rfl]
    exact hne i
  · intro k hk
    rw [hfit,hgit,decide_eq_false hk]

/-- The countable anchored product has the paper's `min {1, sqrt(r/n)}` rate. -/
theorem measuredAgnosticRisk_anchoredNatProduct (r n : ℕ) (hr : 0 < r) (hn : 0 < n) :
    (1/64 : ℝ)*min 1 (Real.sqrt ((r : ℝ)/n)) ≤ measuredAgnosticRisk (anchoredNatProduct r) n ∧
      measuredAgnosticRisk (anchoredNatProduct r) n ≤
        2*finiteAgnosticUpperConstant*min 1 (Real.sqrt ((r : ℝ)/n)) := by
  obtain ⟨f,hf,hf'⟩ := anchoredProduct_basis_realized (fun _ : Fin r => false)
  obtain ⟨g,hg,hg'⟩ := anchoredProduct_basis_realized (fun _ : Fin r => true)
  let i : Fin r := ⟨0,hr⟩
  have hne : f ≠ g := by
    intro h
    have he := (hf' i).symm.trans ((congrFun h (anchoredProductBasis i)).trans (hg' i))
    exact (by decide : false ≠ true) (anchoredProductBitLabel_inj i he)
  obtain ⟨hlo,hhi⟩ := measuredAgnosticRisk_logFree_two_sided
    (anchoredNatProduct_ds_exact r) (anchoredNatProduct_natarajan_exact r) hf hg hne hn
  let t := (r : ℝ)/(n : ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have hmono : min 1 (Real.sqrt t) ≤ agnosticEnvelope (n : ℝ) (r : ℝ) (r : ℝ) :=
    min_le_min_left _ (by change Real.sqrt t ≤ t + Real.sqrt t; linarith)
  have hup : agnosticEnvelope (n : ℝ) (r : ℝ) (r : ℝ) ≤ 2*min 1 (Real.sqrt t) := by
    change min 1 (t+Real.sqrt t) ≤ 2*min 1 (Real.sqrt t)
    by_cases h : Real.sqrt t ≤ 1
    · rw [min_eq_right h]
      have h₀ := (Real.sqrt_nonneg t)
      have hs := Real.sq_sqrt ht
      have ht' : t ≤ Real.sqrt t := by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h)]
      exact (min_le_right _ _).trans (by linarith)
    · rw [min_eq_left (le_of_not_ge h),mul_one]
      exact (min_le_left _ _).trans (by norm_num)
  refine ⟨(mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hlo,hhi.trans ?_⟩
  have hC : 0 ≤ finiteAgnosticUpperConstant := by unfold finiteAgnosticUpperConstant; positivity
  nlinarith only [mul_le_mul_of_nonneg_left hup hC]

end LeanPapers.DirectSums.Risk
