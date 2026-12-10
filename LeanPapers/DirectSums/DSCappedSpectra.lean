import Mathlib.Algebra.Order.Floor.Div
import LeanPapers.DirectSums.DSRegimes

/-! Attaining the alphabet-capped integer spectra of Proposition D.4. -/

namespace LeanPapers.DirectSums.DS

private theorem box_labelCap {X : Type*} {cap : X → ℕ} {A : ℕ} (hA : ∀ x, cap x ≤ A) :
    LabelCap (box cap) A :=
  fun x => ⟨Finset.range (cap x), by simpa using hA x, fun f hf => Finset.mem_range.mpr (hf x)⟩

private theorem box_exact_of_capacity {X : Type*} (cap : X → ℕ) (hpos : ∀ x, 0 < cap x)
    {a s : ℕ} (e : Fin a ↪ X) (he : ∀ x, s ≤ cap x ↔ x ∈ Set.range e) (hs : 0 < s) :
    Exact (box cap) (s-1) a := by
  have ht : s-1+1 = s := by omega
  refine ⟨box_witness cap hpos e (fun i => ht ▸ (he (e i)).mpr ⟨i,rfl⟩),?_⟩
  intro m h
  obtain ⟨x,W,hW,hFit⟩ := h
  have hCoord (i : Fin m) : x i ∈ Set.range e :=
    (he _).mp (ht ▸ hasDim_box_inputCap hW hFit i)
  choose j hj using hCoord
  simpa using Fintype.card_le_of_injective j (fun i k hij => x.injective (by rw [← hj i, ← hj k, hij]))

private theorem productBox_atMost_of_high_inputs {X Z : Type*} (c : X → ℕ) (d : Z → ℕ)
    {a s t : ℕ} (ht : t < s) (hpos : 0 < s) (hdt : ∀ z, d z ≤ t)
    (e : Fin a ↪ X) (he : ∀ x, s ≤ c x * t → x ∈ Set.range e) :
    AtMost (product (box c) (box d)) (s-1) a := by
  intro m h
  obtain ⟨x,W,hW,hFit⟩ := h
  obtain ⟨w,hw⟩ := hW.nonempty
  have hs : s-1+1 = s := by omega
  have fit {u : Fin m → ℕ × ℕ} (hu : u ∈ W) :
      ∃ f ∈ box c, ∃ g ∈ box d, ∀ i, u i = (f (x i).1, g (x i).2) := by
    obtain ⟨_,⟨f,hf,g,hg,rfl⟩,hrep⟩ := hFit u hu
    exact ⟨f,hf,g,hg,hrep⟩
  have bounded (i : Fin m) : s ≤ c (x i).1 * d (x i).2 := by
    obtain ⟨F,hF,hmem⟩ := hW.fiber w hw i
    have hL (k) : (F k i).1 < c (x i).1 ∧ (F k i).2 < d (x i).2 := by
      obtain ⟨f,hf,g,hg,hrep⟩ := fit (hmem k).1
      rw [hrep]
      exact ⟨hf _,hg _⟩
    let code (k) : Fin (c (x i).1) × Fin (d (x i).2) := ⟨⟨_,(hL k).1⟩,⟨_,(hL k).2⟩⟩
    have hinj : Function.Injective code := by
      intro j k he
      exact hF (fiber_coord_inj (hmem j).2 (hmem k).2
        (Prod.ext (congrArg (fun p => p.1.val) he) (congrArg (fun p => p.2.val) he)))
    simpa [hs] using Fintype.card_le_of_injective code hinj
  have hfst : Function.Injective (fun i => (x i).1) := by
    intro i j hij
    by_contra hne
    obtain ⟨F,hF,hmem⟩ := hW.fiber w hw i
    have hL (k) : (F k i).2 < d (x i).2 := by
      obtain ⟨f,hf,g,hg,hrep⟩ := fit (hmem k).1
      rw [hrep]
      exact hg _
    let code (k) : Fin (d (x i).2) := ⟨_,hL k⟩
    have same (k) : (F k i).1 = (w j).1 := by
      obtain ⟨f,hf,g,hg,hrep⟩ := fit (hmem k).1
      exact (congrArg Prod.fst (hrep i)).trans ((congrArg f hij).trans
        ((congrArg Prod.fst (hrep j)).symm.trans (congrArg Prod.fst ((hmem k).2 j (Ne.symm hne)))))
    have hinj : Function.Injective code := by
      intro j k he
      exact hF (fiber_coord_inj (hmem j).2 (hmem k).2
        (Prod.ext ((same j).trans (same k).symm) (congrArg Fin.val he)))
    have hbad : s ≤ d (x i).2 := by simpa [hs] using Fintype.card_le_of_injective code hinj
    exact (not_le_of_gt ht) (hbad.trans (hdt _))
  have hrank (i) : (x i).1 ∈ Set.range e :=
    he _ ((bounded i).trans (Nat.mul_le_mul_left _ (hdt _)))
  choose j hj using hrank
  have hInj : Function.Injective j := fun i k he => hfst (by
    change (x i).1 = (x k).1
    rw [← hj i, ← hj k, he])
  simpa using Fintype.card_le_of_injective j hInj

private def cappedSpectrumCapacity (a j A p : ℕ) : Fin a ⊕ Unit → ℕ
  | .inl i => if i.val < j then A else p
  | .inr _ => 1

/-- The lower spectrum in the mixed-cap regime. The second box has `b`
independent positions of capacity `t`; the first has exactly `j` positions
with sufficient capacity for a product fiber and `a` at its marginal rank. -/
theorem capped_spectrum_attained {A B a b p t s j : ℕ} (hp : 2 ≤ p) (ht : 2 ≤ t)
    (hpA : p ≤ A) (htB : t ≤ B) (hts : t < s) (hpt : p*t < s) (hAt : s ≤ A*t)
    (hja : j ≤ a) (hjb : j ≤ b) :
    ∃ (F : Set (Fin a ⊕ Unit → ℕ)) (G : Set (Fin b ⊕ Unit → ℕ)),
      LabelCap F A ∧ LabelCap G B ∧ Exact F (p-1) a ∧ Exact G (t-1) b ∧
        Exact (product F G) (s-1) j := by
  classical
  let c := cappedSpectrumCapacity a j A p
  let d : Fin b ⊕ Unit → ℕ := Sum.elim (fun _ => t) (fun _ => 1)
  let f : Fin a ↪ Fin a ⊕ Unit := ⟨Sum.inl,Sum.inl_injective⟩
  let g : Fin j ↪ Fin a ⊕ Unit := (⟨Fin.castLE hja,Fin.castLE_injective _⟩ : Fin j ↪ Fin a).trans f
  have hc (x) : 0 < c x := by
    cases x with
    | inl i => change 0 < (if i.val < j then A else p); split <;> omega
    | inr u => exact Nat.zero_lt_one
  have htd : 0 < t := by omega
  have hd (z : Fin b ⊕ Unit) : 0 < d z := by cases z <;> simp [d,htd]
  have hA' (x) : c x ≤ A := by
    cases x with
    | inl i => change (if i.val < j then A else p) ≤ A; split <;> omega
    | inr u => change 1 ≤ A; omega
  have hT (z) : d z ≤ t := by
    cases z with
    | inl i => exact le_rfl
    | inr u => change 1 ≤ t; omega
  have hS : 0 < s := by omega
  refine ⟨box c,box d,box_labelCap hA',box_labelCap (fun z => (hT z).trans htB),?_,?_,?_,?_⟩
  · apply box_exact_of_capacity c hc f _ (by omega)
    rintro (i | u)
    · simp [c,cappedSpectrumCapacity,f]
      split <;> omega
    · simp [c,cappedSpectrumCapacity,f,show ¬p ≤ 1 by omega]
  · apply box_exact_of_capacity d hd (⟨Sum.inl,Sum.inl_injective⟩ : Fin b ↪ Fin b ⊕ Unit) _ htd
    intro z
    cases z with
    | inl i => simp [d]
    | inr u => simp [d,show ¬t ≤ 1 by omega]
  · have hF : HasDim (box c) (A-1) j := box_witness c hc g (fun i => by
      change A-1+1 ≤ (if i.val < j then A else p)
      simp [i.isLt,show A-1+1=A by omega])
    have hG : HasDim (box d) (t-1) j := box_witness d hd
      ((⟨Fin.castLE hjb,Fin.castLE_injective _⟩ : Fin j ↪ Fin b).trans ⟨Sum.inl,Sum.inl_injective⟩)
      (fun _ => by change t-1+1 ≤ t; omega)
    exact hF.align hG (by simpa [show s-1+1=s by omega,show A-1+1=A by omega,show t-1+1=t by omega] using hAt)
  · apply productBox_atMost_of_high_inputs c d hts hS hT g
    rintro (i | u) h
    · by_cases hi : i.val < j
      · exact ⟨⟨i,hi⟩,rfl⟩
      · exact False.elim ((not_le_of_gt hpt) (by simpa [c,cappedSpectrumCapacity,hi] using h))
    · simp [c,cappedSpectrumCapacity] at h
      omega

/-- In the one-sided regime, every value up to the first marginal
dimension is attained using a singleton second class on a one-point domain. -/
theorem capped_spectrum_one_sided_attained {A B a p s j : ℕ} (hp : 2 ≤ p)
    (hps : p < s) (hsA : s ≤ A) (hB : 1 ≤ B) (hja : j ≤ a) :
    ∃ (F : Set (Fin a ⊕ Unit → ℕ)) (G : Set (Unit → ℕ)),
      LabelCap F A ∧ LabelCap G B ∧ Exact F (p-1) a ∧ Exact (product F G) (s-1) j := by
  classical
  let c := cappedSpectrumCapacity a j s p
  let d (_ : Unit) := 1
  let f : Fin a ↪ Fin a ⊕ Unit := ⟨Sum.inl,Sum.inl_injective⟩
  let g : Fin j ↪ Fin a ⊕ Unit := (⟨Fin.castLE hja,Fin.castLE_injective _⟩ : Fin j ↪ Fin a).trans f
  have hc (x) : 0 < c x := by
    cases x with
    | inl i => change 0 < (if i.val < j then s else p); split <;> omega
    | inr u => exact Nat.zero_lt_one
  have hA' (x) : c x ≤ A := by
    cases x with
    | inl i => change (if i.val < j then s else p) ≤ A; split <;> omega
    | inr u => change 1 ≤ A; omega
  refine ⟨box c,box d,box_labelCap hA',box_labelCap (fun _ => hB),?_,?_,?_⟩
  · apply box_exact_of_capacity c hc f _ (by omega)
    rintro (i | u)
    · simp [c,cappedSpectrumCapacity,f]
      split <;> omega
    · simp [c,cappedSpectrumCapacity,f,show ¬p ≤ 1 by omega]
  · have hF : HasDim (box c) (s-1) j := box_witness c hc g (fun i => by
      change s-1+1 ≤ (if i.val < j then s else p)
      simp [i.isLt,show s-1+1=s by omega])
    exact hF.productLeft () (g := fun _ => 0) (fun _ => by simp [d])
  · apply productBox_atMost_of_high_inputs c d (t := 1) (by omega) (by omega) (fun _ => le_rfl) g
    rintro (i | u) h
    · by_cases hi : i.val < j
      · exact ⟨⟨i,hi⟩,rfl⟩
      · exact False.elim ((not_le_of_gt hps) (by simpa [c,cappedSpectrumCapacity,hi] using h))
    · simp [c,cappedSpectrumCapacity] at h
      omega

private def UniquePosition {I X : Type*} (x : I → X) (i : I) : Prop :=
  ∀ j, x j = x i → j = i

private theorem product_cube_unique_available
    {X Y Z L : Type*} {F : Set (X → Y)} {G : Set (Z → L)}
    {q n : ℕ} (hq : 0 < q) {x : Fin n ↪ X × Z} {W : Finset (Fin n → Y × L)}
    (hW : Cube q W) (hFit : ∀ a ∈ W, ∃ f ∈ product F G, ∀ i, a i = f (x i))
    (S : Set X) (T : Set Z)
    (hS : ∀ a ∉ S, ∀ f ∈ F, ∀ g ∈ F, f a = g a)
    (hT : ∀ a ∉ T, ∀ f ∈ G, ∀ g ∈ G, f a = g a)
    (i : Fin n) :
    ((x i).1 ∈ S ∧ UniquePosition (fun j => (x j).1) i) ∨
      ((x i).2 ∈ T ∧ UniquePosition (fun j => (x j).2) i) := by
  classical
  by_contra hNone
  have hLeft := fun h => hNone (Or.inl h)
  have hRight := fun h => hNone (Or.inr h)
  obtain ⟨w,hw⟩ := hW.nonempty
  obtain ⟨e,he,hE⟩ := hW.fiber w hw i
  let t : Fin (q+1) := ⟨1,by omega⟩
  have off : SameOff i (e 0) (e t) :=
    fun j hj => ((hE 0).2 j hj).trans (((hE t).2 j hj).symm)
  obtain ⟨_,⟨f,hf,g,hg,rfl⟩,h₀⟩ := hFit (e 0) (hE 0).1
  obtain ⟨_,⟨f',hf',g',hg',rfl⟩,h₁⟩ := hFit (e t) (hE t).1
  have fstEq : f (x i).1 = f' (x i).1 := by
    by_cases hmem : (x i).1 ∈ S
    · have h := fun (h : UniquePosition (fun j => (x j).1) i) => hLeft ⟨hmem,h⟩
      have hDup : ¬ ∀ j, (x j).1 = (x i).1 → j = i := h
      push Not at hDup
      obtain ⟨j,hj,hji⟩ := hDup
      rw [← hj]
      exact (congrArg Prod.fst (h₀ j)).symm.trans
        ((congrArg Prod.fst (off j hji)).trans (congrArg Prod.fst (h₁ j)))
    · exact hS _ hmem f hf f' hf'
  have sndEq : g (x i).2 = g' (x i).2 := by
    by_cases hmem : (x i).2 ∈ T
    · have h := fun (h : UniquePosition (fun j => (x j).2) i) => hRight ⟨hmem,h⟩
      have hDup : ¬ ∀ j, (x j).2 = (x i).2 → j = i := h
      push Not at hDup
      obtain ⟨j,hj,hji⟩ := hDup
      rw [← hj]
      exact (congrArg Prod.snd (h₀ j)).symm.trans
        ((congrArg Prod.snd (off j hji)).trans (congrArg Prod.snd (h₁ j)))
    · exact hT _ hmem g hg g' hg'
  have hEq : e 0 i = e t i := (h₀ i).trans ((Prod.ext fstEq sndEq).trans (h₁ i).symm)
  have h0 := congrArg Fin.val (he (eq_of_sameOff_of_eq off hEq))
  simp [t] at h0

/-- For positive rank, every queried pair has an endpoint used only by
that pair. Counting the degree-one endpoints gives the finite-domain bound. -/
theorem product_finite_domains_upper {X Y Z L : Type*} [Fintype X] [Fintype Z]
    {F : Set (X → Y)} {G : Set (Z → L)} {q : ℕ} (hq : 0 < q) :
    AtMost (product F G) q
      (max (max (Fintype.card X) (Fintype.card Z)) (Fintype.card X + Fintype.card Z - 2)) := by
  classical
  intro n hn
  obtain ⟨x,W,hW,hFit⟩ := hn
  let f (i : Fin n) := (x i).1
  let g (i : Fin n) := (x i).2
  by_cases hf : Function.Injective f
  · exact (show n ≤ Fintype.card X by simpa using Fintype.card_le_of_injective f hf).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  by_cases hg : Function.Injective g
  · exact (show n ≤ Fintype.card Z by simpa using Fintype.card_le_of_injective g hg).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have hLeaf (i : Fin n) : UniquePosition f i ∨ UniquePosition g i := by
    simpa only [f,g,Set.mem_univ,true_and] using
      product_cube_unique_available hq hW hFit Set.univ Set.univ
        (fun a hn => (hn (Set.mem_univ a)).elim) (fun a hn => (hn (Set.mem_univ a)).elim) i
  simp only [Function.Injective] at hf hg
  push Not at hf hg
  obtain ⟨a,b,hab,hne⟩ := hf
  obtain ⟨c,d,hcd,hne'⟩ := hg
  let A := (Finset.univ : Finset (Fin n)).filter (UniquePosition f)
  let B := (Finset.univ : Finset (Fin n)).filter (fun i => ¬ UniquePosition f i)
  have hA (i) : i ∈ A → UniquePosition f i := fun hi => (Finset.mem_filter.mp hi).2
  have hB (i) : i ∈ B → UniquePosition g i := fun hi =>
    (hLeaf i).resolve_left (Finset.mem_filter.mp hi).2
  have hcA : A.card ≤ Fintype.card X - 1 := by
    have h := Finset.card_le_card_of_injOn (s := A) (t := Finset.univ.erase (f a)) f
      (fun i hi => Finset.mem_erase.mpr ⟨fun he => hne (((hA i hi) a he.symm).trans
        ((hA i hi) b (hab.symm.trans he.symm)).symm),Finset.mem_univ _⟩)
      (fun i _ j hj he => hA j hj i he)
    simpa using h
  have hcB : B.card ≤ Fintype.card Z - 1 := by
    have h := Finset.card_le_card_of_injOn (s := B) (t := Finset.univ.erase (g c)) g
      (fun i hi => Finset.mem_erase.mpr ⟨fun he => hne' (((hB i hi) c he.symm).trans
        ((hB i hi) d (hcd.symm.trans he.symm)).symm),Finset.mem_univ _⟩)
      (fun i _ j hj he => hB j hj i he)
    simpa using h
  have hn : A.card + B.card = n := by
    simpa only [A,B,Finset.card_univ,Fintype.card_fin] using
      (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not (UniquePosition f)
  have hposX : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨f a⟩
  have hposZ : 0 < Fintype.card Z := Fintype.card_pos_iff.mpr ⟨g c⟩
  exact le_trans (show n ≤ Fintype.card X + Fintype.card Z - 2 by omega) (le_max_right _ _)

/-- If each factor can vary only on a specified finite set, the sum of
those set sizes bounds every positive-rank product witness. -/
theorem product_upper_of_constant_off {X Y Z L : Type*} {F : Set (X → Y)} {G : Set (Z → L)}
    {q : ℕ} (hq : 0 < q) (S : Finset X) (T : Finset Z)
    (hS : ∀ a ∉ S, ∀ f ∈ F, ∀ g ∈ F, f a = g a)
    (hT : ∀ a ∉ T, ∀ f ∈ G, ∀ g ∈ G, f a = g a) :
    AtMost (product F G) q (S.card + T.card) := by
  classical
  intro n hn
  obtain ⟨x,W,hW,hFit⟩ := hn
  let f (i : Fin n) := (x i).1
  let g (i : Fin n) := (x i).2
  let P (i : Fin n) := f i ∈ S ∧ UniquePosition f i
  let Q (i : Fin n) := g i ∈ T ∧ UniquePosition g i
  have hChoices (i : Fin n) : P i ∨ Q i :=
    product_cube_unique_available hq hW hFit (↑S) (↑T) hS hT i
  let left := (Finset.univ : Finset (Fin n)).filter P
  let right := (Finset.univ : Finset (Fin n)).filter (fun i => ¬ P i)
  have hL (i) : i ∈ left → P i := fun hi => (Finset.mem_filter.mp hi).2
  have hR (i) : i ∈ right → Q i := fun hi => (hChoices i).resolve_left (Finset.mem_filter.mp hi).2
  have hcL : left.card ≤ S.card := Finset.card_le_card_of_injOn f (fun i hi => (hL i hi).1)
    (fun i _ j hj he => (hL j hj).2 i he)
  have hcR : right.card ≤ T.card := Finset.card_le_card_of_injOn g (fun i hi => (hR i hi).1)
    (fun i _ j hj he => (hR j hj).2 i he)
  have he : left.card + right.card = n := by
    simpa only [left,right,Finset.card_univ,Fintype.card_fin] using
      (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not P
  exact he ▸ Nat.add_le_add hcL hcR


private def prefixCapacity (n a s : ℕ) (i : Fin n) : ℕ :=
  if i.val < a then s else 1

private abbrev prefixBox (n a q : ℕ) : Set (Fin n → ℕ) :=
  box (prefixCapacity n a (q+1))

private theorem prefixBox_witness {n a q : ℕ} (ha : a ≤ n) :
    HasDim (prefixBox n a q) q a :=
  box_witness _ (fun i => by unfold prefixCapacity; split <;> omega)
    (⟨Fin.castLE ha,Fin.castLE_injective ha⟩ : Fin a ↪ Fin n)
    (fun i => by change q+1 ≤ (if i.val < a then q+1 else 1); rw [if_pos i.isLt])

private theorem prefixBox_zero {n a q : ℕ} : (fun _ : Fin n => 0) ∈ prefixBox n a q :=
  fun i => by change 0 < (if i.val < a then q+1 else 1); split <;> omega

private theorem prefixBox_slice_witness {n a q : ℕ} (ha : a < n) :
    HasDim (slice (prefixBox n a q) ⟨a,ha⟩ 0) q a :=
  (prefixBox_witness ha.le).mono (fun f hf => by
    have h0 : f ⟨a,ha⟩ < (if a < a then q+1 else 1) := hf _
    simp only [lt_self_iff_false,if_false] at h0
    exact ⟨hf,by omega⟩)

private def prefixInputs {n a : ℕ} (ha : a ≤ n) : Finset (Fin n) :=
  Finset.univ.map (⟨Fin.castLE ha,Fin.castLE_injective ha⟩ : Fin a ↪ Fin n)

private theorem prefixBox_constant_off {n a q : ℕ} (ha : a ≤ n) (i : Fin n)
    (hi : i ∉ prefixInputs ha) (f : Fin n → ℕ) (hf : f ∈ prefixBox n a q)
    (g : Fin n → ℕ) (hg : g ∈ prefixBox n a q) : f i = g i := by
  have hge : ¬ i.val < a :=
    fun h => hi (Finset.mem_map.mpr ⟨⟨i.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩)
  have hb (v : Fin n → ℕ) (hv : v ∈ prefixBox n a q) : v i = 0 := by
    have h : v i < (if i.val < a then q+1 else 1) := hv i
    rw [if_neg hge] at h
    omega
  exact (hb f hf).trans (hb g hg).symm

private theorem prefixBox_product_exact {N M a b q : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hq : 0 < q) (ha : a ≤ N) (hb : b ≤ M) (hCases : a = 0 ∨ b = 0 ∨ (a < N ∧ b < M)) :
    Exact (product (prefixBox N a q) (prefixBox M b q)) q (a+b) := by
  refine ⟨?_,?_⟩
  · rcases hCases with rfl | rfl | ⟨hA,hB⟩
    · simpa only [Nat.zero_add] using
        (prefixBox_witness hb).productRight (F := prefixBox N 0 q) (⟨0,hN⟩ : Fin N) prefixBox_zero
    · simpa only [Nat.add_zero] using
        (prefixBox_witness ha).productLeft (G := prefixBox M 0 q) (⟨0,hM⟩ : Fin M) prefixBox_zero
    · exact (prefixBox_slice_witness hA).anchored_product hq (prefixBox_slice_witness hB)
  · simpa only [prefixInputs,Finset.card_map,Finset.card_univ,Fintype.card_fin] using
      product_upper_of_constant_off hq (prefixInputs ha) (prefixInputs hb)
        (prefixBox_constant_off ha) (prefixBox_constant_off hb)

private theorem prefixBox_labelCap {n a q A : ℕ} (hA : q+1 ≤ A) :
    LabelCap (prefixBox n a q) A := by
  apply box_labelCap
  intro i
  unfold prefixCapacity
  split <;> omega

/-- With positive rank and nonempty finite domains, the large-cap
spectrum consists of all values up to the star-forest bound. -/
theorem capped_spectrum_large_caps_iff {N M A B q j : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hq : 0 < q) (hA : q+1 ≤ A) (hB : q+1 ≤ B) :
    (∃ (F : Set (Fin N → ℕ)) (G : Set (Fin M → ℕ)),
        LabelCap F A ∧ LabelCap G B ∧ Exact (product F G) q j) ↔
      j ≤ max (max N M) (N+M-2) := by
  constructor
  · rintro ⟨F,G,_,_,h⟩
    simpa only [Fintype.card_fin] using product_finite_domains_upper hq j h.1
  · intro hj
    have hSplit : ∃ a b, a ≤ N ∧ b ≤ M ∧ a+b=j ∧
        (a = 0 ∨ b = 0 ∨ (a < N ∧ b < M)) := by
      by_cases hjN : j ≤ N
      · exact ⟨j,0,hjN,Nat.zero_le _,Nat.add_zero _,Or.inr (Or.inl rfl)⟩
      by_cases hjM : j ≤ M
      · exact ⟨0,j,Nat.zero_le _,hjM,Nat.zero_add _,Or.inl rfl⟩
      have hsum : j ≤ N+M-2 := by
        simp only [le_max_iff] at hj
        omega
      exact ⟨N-1,j-(N-1),by omega,by omega,by omega,Or.inr (Or.inr ⟨by omega,by omega⟩)⟩
    obtain ⟨a,b,ha,hb,rfl,hCases⟩ := hSplit
    exact ⟨prefixBox N a q,prefixBox M b q,prefixBox_labelCap hA,prefixBox_labelCap hB,
      prefixBox_product_exact hN hM hq ha hb hCases⟩


private theorem ceilDiv_rank_bounds {s d : ℕ} (hd : 0 < d) (h : d < s) :
    2 ≤ s ⌈/⌉ d ∧ d * (s ⌈/⌉ d - 1) < s := by
  have hp : 2 ≤ s ⌈/⌉ d := by
    by_contra! hn
    have hBad := (ceilDiv_le_iff_le_mul hd).mp (show s ⌈/⌉ d ≤ 1 by omega)
    rw [Nat.mul_one] at hBad
    omega
  refine ⟨hp,?_⟩
  by_contra! hn
  have hBad := (ceilDiv_le_iff_le_mul hd).mpr hn
  omega

private theorem ceilDiv_lt_self_of_two {s d : ℕ} (hs : 2 ≤ s) (hd : 2 ≤ d) :
    s ⌈/⌉ d < s := by
  have h : s ≤ d*(s-1) :=
    (show s ≤ 2*(s-1) by omega).trans (Nat.mul_le_mul_right _ hd)
  have h' := (ceilDiv_le_iff_le_mul (show 0 < d by omega)).mpr h
  omega

private theorem anchoredBox_labelCap {a s A : ℕ} (hs : s ≤ A) (hA : 1 ≤ A) :
    LabelCap (anchoredBox a s) A := by
  apply box_labelCap
  rintro (i | u)
  · exact hs
  · exact hA

/-- The full middle alphabet-cap spectrum, with the two marginal thresholds
given by ceiling division. -/
theorem capped_spectrum_middle_iff {A B s a b j : ℕ}
    (hAs : A < s) (hBs : B < s) (hsAB : s ≤ A*B) :
    let p := s ⌈/⌉ B
    let t := s ⌈/⌉ A
    (∃ (F : Set (Fin a ⊕ Unit → ℕ)) (G : Set (Fin b ⊕ Unit → ℕ)),
      LabelCap F A ∧ LabelCap G B ∧ Exact F (p-1) a ∧ Exact G (t-1) b ∧
        Exact (product F G) (s-1) j) ↔
      if s ≤ p*t then j = min a b else j ≤ min a b := by
  let p := s ⌈/⌉ B
  let t := s ⌈/⌉ A
  change (∃ (F : Set (Fin a ⊕ Unit → ℕ)) (G : Set (Fin b ⊕ Unit → ℕ)),
    LabelCap F A ∧ LabelCap G B ∧ Exact F (p-1) a ∧ Exact G (t-1) b ∧
      Exact (product F G) (s-1) j) ↔ _
  have hA : 2 ≤ A := by
    by_contra! h
    have hb : A*B ≤ B := by simpa using Nat.mul_le_mul_right B (show A ≤ 1 by omega)
    omega
  have hB : 2 ≤ B := by
    by_contra! h
    have hb : A*B ≤ A := by simpa using Nat.mul_le_mul_left A (show B ≤ 1 by omega)
    omega
  have hA' : 0 < A := by omega
  have hB' : 0 < B := by omega
  have hS : s-1+1 = s := by omega
  obtain ⟨hp,hSmallP⟩ := ceilDiv_rank_bounds hB' hBs
  obtain ⟨ht,hSmallT⟩ := ceilDiv_rank_bounds hA' hAs
  have hpA : p ≤ A := (ceilDiv_le_iff_le_mul hB').mpr (by simpa [Nat.mul_comm] using hsAB)
  have htB : t ≤ B := (ceilDiv_le_iff_le_mul hA').mpr hsAB
  have hsAt : s ≤ A*t := (ceilDiv_le_iff_le_mul hA').mp le_rfl
  have htS : t < s := ceilDiv_lt_self_of_two (by omega) hA
  have hp1 : p-1+1 = p := by change 2 ≤ p at hp; omega
  have ht1 : t-1+1 = t := by change 2 ≤ t at ht; omega
  have capped {F : Set (Fin a ⊕ Unit → ℕ)} {G : Set (Fin b ⊕ Unit → ℕ)}
      (hF : LabelCap F A) (hG : LabelCap G B)
      (hFa : Exact F (p-1) a) (hGb : Exact G (t-1) b) :
      AtMost (product F G) (s-1) (min a b) :=
    capped_upper_bound hF hG (by change 2 ≤ p at hp; omega) (by change 2 ≤ t at ht; omega)
      (by simpa only [hS] using hSmallP) (by simpa only [hS] using hSmallT) hFa.2 hGb.2
  have aligned {F : Set (Fin a ⊕ Unit → ℕ)} {G : Set (Fin b ⊕ Unit → ℕ)}
      (hF : Exact F (p-1) a) (hG : Exact G (t-1) b) (hAlign : s ≤ p*t) :
      HasDim (product F G) (s-1) (min a b) :=
    alignment_lower_bound hF.1 hG.1 (by simpa only [hS,hp1,ht1] using hAlign)
  by_cases hg : s ≤ p*t
  · rw [if_pos hg]
    constructor
    · rintro ⟨F,G,hF,hG,hFa,hGb,hProd⟩
      exact le_antisymm (capped hF hG hFa hGb j hProd.1) (hProd.2 _ (aligned hFa hGb hg))
    · rintro rfl
      have hF := anchoredBox_labelCap (a := a) hpA (by omega)
      have hG := anchoredBox_labelCap (a := b) htB (by omega)
      have hFa := anchoredBox_exact a p (p-1) (by change 2 ≤ p at hp; omega) hp1.le
      have hGb := anchoredBox_exact b t (t-1) (by change 2 ≤ t at ht; omega) ht1.le
      exact ⟨_,_,hF,hG,hFa,hGb,aligned hFa hGb hg,capped hF hG hFa hGb⟩
  · rw [if_neg hg]
    constructor
    · rintro ⟨F,G,hF,hG,hFa,hGb,hProd⟩
      exact capped hF hG hFa hGb j hProd.1
    · intro hj
      exact capped_spectrum_attained hp ht hpA htB htS (lt_of_not_ge hg) hsAt
        ((le_min_iff.mp hj).1) ((le_min_iff.mp hj).2)

/-- With at least two labels allowed on the small-cap side, the
one-sided spectrum is the whole interval up to the recovered rank. -/
theorem capped_spectrum_one_sided_iff {A B s a j : ℕ}
    (hB : 2 ≤ B) (hBs : B < s) (hsA : s ≤ A) :
    (∃ (F : Set (Fin a ⊕ Unit → ℕ)) (G : Set (Unit → ℕ)),
      LabelCap F A ∧ LabelCap G B ∧ Exact F (s ⌈/⌉ B - 1) a ∧ Exact (product F G) (s-1) j)
      ↔ j ≤ a := by
  obtain ⟨hp,hSmall⟩ := ceilDiv_rank_bounds (show 0 < B by omega) hBs
  constructor
  · rintro ⟨F,G,_,hG,hF,hProd⟩
    exact hF.2 _ (capped_first_projection hG (by omega) (by simpa [show s-1+1=s by omega] using hSmall) hProd.1)
  · intro hj
    exact capped_spectrum_one_sided_attained hp (ceilDiv_lt_self_of_two (by omega) hB)
      hsA (by omega) hj

/-- A factor with at most one realized label at each input leaves the
other factor's positive-rank dimension unchanged. -/
theorem capped_spectrum_unit_side_exact {X Y Z L : Type*} {F : Set (X → Y)} {G : Set (Z → L)}
    {q a : ℕ} (hq : 0 < q) (hG : LabelCap G 1) (z₀ : Z) {g : Z → L} (hg : g ∈ G)
    (hF : Exact F q a) : Exact (product F G) q a :=
  ⟨hF.1.productLeft z₀ hg, fun _ h =>
    hF.2 _ (capped_first_projection hG hq (by simp) h)⟩


/-- The one-sided ceiling projection works on arbitrary domains. -/
theorem capped_one_sided_upper {X Y Z L : Type*} {F : Set (X → Y)} {G : Set (Z → L)}
    {B s a : ℕ} (hB : 0 < B) (hBs : B < s) (hG : LabelCap G B)
    (hF : AtMost F (s ⌈/⌉ B - 1) a) : AtMost (product F G) (s-1) a := by
  obtain ⟨hp,hSmall⟩ := ceilDiv_rank_bounds hB hBs
  intro n hn
  exact hF _ (capped_first_projection hG (by omega)
    (by simpa only [show s-1+1=s by omega] using hSmall) hn)

/-- With nonempty factor classes, an unattainable fiber threshold gives
exact dimension zero. -/
theorem capped_product_exact_zero {X Y Z L : Type*} {F : Set (X → Y)} {G : Set (Z → L)}
    {A B q : ℕ} (hF : LabelCap F A) (hG : LabelCap G B) (hAB : A*B < q+1)
    (hFn : F.Nonempty) (hGn : G.Nonempty) : Exact (product F G) q 0 := by
  obtain ⟨f,hf⟩ := hFn
  obtain ⟨g,hg⟩ := hGn
  let w : Fin 0 → Y × L := Fin.elim0
  refine ⟨?_,product_zero_of_labelCaps hF hG hAB⟩
  refine ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩, {w}, ⟨⟨w,by simp⟩,fun _ _ i => Fin.elim0 i⟩,?_⟩
  intro u hu
  exact ⟨_,⟨f,hf,g,hg,rfl⟩,fun i => Fin.elim0 i⟩

end LeanPapers.DirectSums.DS
