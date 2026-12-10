import LeanPapers.DirectSums.Natarajan
import LeanPapers.DirectSums.Risk.CalibratedMenuStage
import Mathlib.Data.Nat.Choose.Sum

/-! The finite Natarajan–Sauer bound used for the encoded comparison traces. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- No tuple of more than `v` points is Natarajan-shattered. -/
def natarajanAtMost {X Y : Type*} (H : Set (X → Y)) (v : ℕ) : Prop :=
  ∀ (k : ℕ) (x : Fin k → X), NatarajanShatters H x → k ≤ v

private def tailClass {Y : Type*} {n : ℕ} (F : Finset (Fin (n + 1) → Y)) : Finset (Fin n → Y) :=
  F.image Fin.tail

private def tailSlice {Y : Type*} {n : ℕ} (F : Finset (Fin (n + 1) → Y)) (y : Y) : Finset (Fin n → Y) :=
  (F.filter (fun f => f 0 = y)).image Fin.tail

private theorem mem_tailSlice {Y : Type*} {n : ℕ} {F : Finset (Fin (n + 1) → Y)} {y : Y} {f : Fin n → Y} :
    f ∈ tailSlice F y ↔ ∃ g ∈ F, g 0 = y ∧ Fin.tail g = f := by
  simp [tailSlice, Finset.mem_image, Finset.mem_filter, and_assoc]

private theorem tailClass_atMost {Y : Type*} {n v : ℕ} {F : Finset (Fin (n + 1) → Y)}
    (h : natarajanAtMost (F : Set (Fin (n + 1) → Y)) v) :
    natarajanAtMost ((tailClass F) : Set (Fin n → Y)) v := by
  intro k x hx
  rcases hx with ⟨label, hne, hselect⟩
  apply h k (Fin.succ ∘ x)
  refine ⟨label, hne, fun b => ?_⟩
  obtain ⟨g, hg, hfit⟩ := hselect b
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
  exact ⟨f, hf, hfit⟩

private theorem intersect_tailSlice_atMost {Y : Type*} {n v : ℕ} {F : Finset (Fin (n + 1) → Y)}
    (h : natarajanAtMost (F : Set (Fin (n + 1) → Y)) (v + 1)) {y z : Y} (hyz : y ≠ z) :
    natarajanAtMost ((tailSlice F y ∩ tailSlice F z : Finset (Fin n → Y)) : Set (Fin n → Y)) v := by
  intro k x hx
  rcases hx with ⟨lab, hne, hselect⟩
  let labels : Fin (k + 1) → Bool → Y := Fin.cons (fun b => if b then z else y) lab
  have hs : NatarajanShatters (F : Set (Fin (n + 1) → Y)) (Fin.cons 0 (Fin.succ ∘ x)) := by
    refine ⟨labels, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [labels, hyz]
      · simpa only [labels, Fin.cons_succ] using hne j
    · intro b
      obtain ⟨g, hg, hfit⟩ := hselect (Fin.tail b)
      rcases Finset.mem_inter.mp hg with ⟨hgy, hgz⟩
      have hs : ∃ f ∈ F, f 0 = (if b 0 then z else y) ∧ Fin.tail f = g := by
        cases hb : b 0 with
        | false => simpa only [hb, Bool.false_eq_true, if_false] using mem_tailSlice.mp hgy
        | true => simpa only [hb, if_true] using mem_tailSlice.mp hgz
      obtain ⟨f, hf, hf0, hfg⟩ := hs
      refine ⟨f, hf, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [labels, Fin.cons_zero] using hf0
      · have he := congrFun hfg (x j)
        exact he.trans (hfit j)
  exact Nat.le_of_succ_le_succ (h (k + 1) _ hs)

private theorem trace_eq_head_tail {Y : Type*} {n : ℕ} {f g : Fin (n + 1) → Y}
    (h₀ : f 0 = g 0) (ht : Fin.tail f = Fin.tail g) : f = g := by
  rw [← Fin.cons_self_tail f, ← Fin.cons_self_tail g, h₀, ht]

private theorem natarajan_zero_card_le {X Y : Type*} {F : Finset (X → Y)}
    (hF : natarajanAtMost (F : Set (X → Y)) 0) : F.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro f hf g hg
  by_contra! hne
  have hdiff : ∃ x, f x ≠ g x := by by_contra! hh; exact hne (funext hh)
  obtain ⟨x, hx⟩ := hdiff
  have hs : NatarajanShatters (F : Set (X → Y)) (fun _ : Fin 1 => x) := by
    refine ⟨fun _ b => if b then g x else f x, fun _ => by simpa using hx, fun b => ?_⟩
    cases hb : b 0 with
    | false => exact ⟨f, hf, fun i => by have hi : i = 0 := Subsingleton.elim _ _; simp [hi, hb]⟩
    | true => exact ⟨g, hg, fun i => by have hi : i = 0 := Subsingleton.elim _ _; simp [hi, hb]⟩
  exact (by decide : ¬ 1 ≤ 0) (hF 1 _ hs)

private abbrev DistinctPair (Y : Type*) := {p : Y × Y // p.1 ≠ p.2}

private theorem natarajan_tail_count {Y : Type*} [Fintype Y] {n : ℕ} (F : Finset (Fin (n + 1) → Y)) :
    F.card ≤ (tailClass F).card + ∑ p : DistinctPair Y, (tailSlice F p.val.1 ∩ tailSlice F p.val.2).card := by
  let T := tailClass F
  let C (p : DistinctPair Y) := tailSlice F p.val.1 ∩ tailSlice F p.val.2
  have hrep (t : T) : ∃ f ∈ F, Fin.tail f = t.val := Finset.mem_image.mp t.property
  choose rep hrep_mem hrep_tail using hrep
  let t (f : F) : T := ⟨Fin.tail f.val, Finset.mem_image.mpr ⟨f.val, f.property, rfl⟩⟩
  let p (f : F) (h : f.val 0 ≠ rep (t f) 0) : DistinctPair Y := ⟨(f.val 0, rep (t f) 0), h⟩
  have hC (f : F) (h : f.val 0 ≠ rep (t f) 0) : Fin.tail f.val ∈ C (p f h) := by
    apply Finset.mem_inter.mpr
    exact ⟨mem_tailSlice.mpr ⟨f.val, f.property, rfl, rfl⟩,
      mem_tailSlice.mpr ⟨rep (t f), hrep_mem (t f), rfl, hrep_tail (t f)⟩⟩
  let inj (f : F) : T ⊕ (Σ p : DistinctPair Y, ↥(C p)) :=
    if h : f.val 0 = rep (t f) 0 then Sum.inl (t f) else Sum.inr ⟨p f h, ⟨Fin.tail f.val, hC f h⟩⟩
  have hinj : Function.Injective inj := by
    intro f g h
    by_cases hf : f.val 0 = rep (t f) 0 <;> by_cases hg : g.val 0 = rep (t g) 0
    · have ht : t f = t g := Sum.inl.inj (by simpa only [inj, dif_pos hf, dif_pos hg] using h)
      apply Subtype.ext
      exact trace_eq_head_tail (hf.trans ((congrArg (fun z => rep z 0) ht).trans hg.symm)) (congrArg Subtype.val ht)
    · simp [inj, hf, hg] at h
    · simp [inj, hf, hg] at h
    · have he : (⟨p f hf, ⟨Fin.tail f.val, hC f hf⟩⟩ : Σ p : DistinctPair Y, ↥(C p)) =
          ⟨p g hg, ⟨Fin.tail g.val, hC g hg⟩⟩ := Sum.inr.inj (by simpa only [inj, dif_neg hf, dif_neg hg] using h)
      let proj (u : Σ p : DistinctPair Y, ↥(C p)) := (u.1.val.1, u.2.val)
      have he' := congrArg proj he
      apply Subtype.ext
      exact trace_eq_head_tail (congrArg Prod.fst he') (congrArg Prod.snd he')
  have hc := Fintype.card_le_of_injective inj hinj
  simpa only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe, T, C] using hc

/-- The polynomial trace count with one weight per pair of labels. -/
def natarajanTraceBudget (n v L : ℕ) : ℕ := ∑ i ∈ Finset.range (v + 1), n.choose i * L ^ i

private theorem traceBudget_one_le (n v L : ℕ) : 1 ≤ natarajanTraceBudget n v L := by
  unfold natarajanTraceBudget
  simpa using (Finset.single_le_sum (f := fun i : ℕ => n.choose i * L ^ i)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ v)))

private theorem traceBudget_succ_succ (n v L : ℕ) :
    natarajanTraceBudget (n + 1) (v + 1) L = natarajanTraceBudget n (v + 1) L + L * natarajanTraceBudget n v L := by
  unfold natarajanTraceBudget
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (f := fun i => n.choose i * L ^ i)]
  simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_succ_succ', add_mul, pow_succ,
    Finset.sum_add_distrib]
  have he : (∑ i ∈ Finset.range (v + 1), n.choose i * (L ^ i * L)) =
      L * ∑ i ∈ Finset.range (v + 1), n.choose i * L ^ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he]
  ring

/-- The finite Natarajan–Sauer upper bound, obtained by the projection-and-overlap
recurrence. No uniform convergence or partial disambiguation assumption is used. -/
theorem natarajanTrace_card_le {Y : Type*} [Fintype Y] (n v : ℕ)
    (F : Finset (Fin n → Y)) (hF : natarajanAtMost (F : Set (Fin n → Y)) v) :
    F.card ≤ natarajanTraceBudget n v ((Fintype.card Y) ^ 2) := by
  let L := (Fintype.card Y) ^ 2
  have hpair : Fintype.card (DistinctPair Y) ≤ L := by
    calc
      _ ≤ Fintype.card (Y × Y) := Fintype.card_le_of_injective (fun p : DistinctPair Y => p.val) Subtype.val_injective
      _ = L := by simp [L, Fintype.card_prod, pow_two]
  induction n generalizing v with
  | zero =>
    have h : F.card ≤ 1 := Finset.card_le_one.mpr (fun f _ g _ => funext fun i => i.elim0)
    exact h.trans (traceBudget_one_le _ _ _)
  | succ n ih =>
    cases v with
    | zero => exact (natarajan_zero_card_le hF).trans (traceBudget_one_le _ _ _)
    | succ v =>
      let B := natarajanTraceBudget n v L
      have htail := ih (v + 1) (tailClass F) (tailClass_atMost hF)
      have hpairwise (p : DistinctPair Y) : (tailSlice F p.val.1 ∩ tailSlice F p.val.2).card ≤ B :=
        ih v _ (intersect_tailSlice_atMost hF p.property)
      refine (natarajan_tail_count F).trans ?_
      rw [traceBudget_succ_succ]
      apply add_le_add htail
      calc
        _ ≤ ∑ _p : DistinctPair Y, B := Finset.sum_le_sum (fun p _ => hpairwise p)
        _ = Fintype.card (DistinctPair Y) * B := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hpair

/-- A trace budget at positive dimension is at most `(e*n*L/v)^v`, stated logarithmically. -/
theorem log_natarajanTraceBudget_le {n v L : ℕ} (hv : 0 < v) (hnv : v ≤ n) (hL : 0 < L) :
    Real.log (natarajanTraceBudget n v L : ℝ) ≤
      (v : ℝ) * (1 + Real.log (((n : ℝ) * (L : ℝ)) / (v : ℝ))) := by
  let x := (v : ℝ) / ((n : ℝ) * (L : ℝ))
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hv.trans_le hnv
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hL₁ : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hx₀ : 0 < x := div_pos hv' (mul_pos hn' hL')
  have hx₁ : x ≤ 1 := by
    apply (div_le_one₀ (mul_pos hn' hL')).mpr
    calc
      _ ≤ (n : ℝ) := by exact_mod_cast hnv
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hL₁ hn'.le]
  let a (i : ℕ) : ℝ := ((n.choose i : ℕ) : ℝ) * (L : ℝ) ^ i
  let b (i : ℕ) : ℝ := ((L : ℝ) * x) ^ i * (n.choose i : ℝ)
  have ht : (natarajanTraceBudget n v L : ℝ) * x ^ v ≤ ((L : ℝ) * x + 1) ^ n := by
    calc
      _ = ∑ i ∈ Finset.range (v + 1), a i * x ^ v := by
        unfold natarajanTraceBudget
        push_cast
        rw [Finset.sum_mul]
      _ ≤ ∑ i ∈ Finset.range (v + 1), b i := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have he := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx₀.le hx₁ hi') (show 0 ≤ a i by dsimp [a]; positivity)
        refine he.trans_eq ?_
        unfold a b
        rw [mul_pow]
        ring
      _ ≤ ∑ i ∈ Finset.range (n + 1), b i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hnv)) (fun i _ _ => by dsimp [b]; positivity)
      _ = _ := by rw [add_pow]; simp [b]
  have hpow := pow_le_pow_left₀ (show 0 ≤ (L : ℝ) * x + 1 by positivity) (Real.add_one_le_exp ((L : ℝ) * x)) n
  rw [← Real.exp_nat_mul] at hpow
  have hnx : (n : ℝ) * ((L : ℝ) * x) = (v : ℝ) := by unfold x; field_simp
  rw [hnx] at hpow
  have hB : 0 < (natarajanTraceBudget n v L : ℝ) := by exact_mod_cast traceBudget_one_le n v L
  have hlog := Real.log_le_log (mul_pos hB (pow_pos hx₀ _)) (ht.trans hpow)
  rw [Real.log_mul hB.ne' (pow_pos hx₀ _).ne', Real.log_pow, Real.log_exp] at hlog
  have hratio : Real.log x = -Real.log (((n : ℝ) * (L : ℝ)) / (v : ℝ)) := by
    unfold x
    rw [Real.log_div hv'.ne' (mul_pos hn' hL').ne', Real.log_div (mul_pos hn' hL').ne' hv'.ne']
    ring
  rw [hratio] at hlog
  linarith

/-- Restricting to fully defined traces and renaming retained labels injectively at each
coordinate preserves the Natarajan-dimension upper bound. -/
theorem natarajanAtMost_trace_rename {X Y A : Type*} {H : Set (X → Y)} {v k : ℕ}
    (hH : natarajanAtMost H v) (x : Fin k → X) (decode : Fin k → A → Y)
    (hdecode : ∀ i, Function.Injective (decode i)) (T : Set (Fin k → A))
    (hT : ∀ f ∈ T, ∃ h ∈ H, ∀ i, h (x i) = decode i (f i)) : natarajanAtMost T v := by
  intro m y hy
  rcases hy with ⟨label, hne, hsel⟩
  apply hH m (x ∘ y)
  refine ⟨fun i b => decode (y i) (label i b), fun i => (hdecode (y i)).ne (hne i), fun s => ?_⟩
  obtain ⟨f, hf, hfit⟩ := hsel s
  obtain ⟨g, hg, hgf⟩ := hT f hf
  exact ⟨g, hg, fun i => (hgf (y i)).trans (congrArg (decode (y i)) (hfit i))⟩

/-- The bit traces of a position-dependent binary encoding that realizes all `2^k`
patterns need at most `8 v log(2K)` coordinates. This supplies the VC bound in Step 3. -/
theorem bit_shattering_card_le {Y : Type*} [Fintype Y] [Nonempty Y] {k v : ℕ} (hv : 0 < v)
    (T : Finset (Fin k → Y)) (hT : natarajanAtMost (T : Set (Fin k → Y)) v)
    (bit : Fin k → Y → Bool) (hs : ∀ b : Fin k → Bool, ∃ f ∈ T, ∀ i, bit i (f i) = b i) :
    (k : ℝ) ≤ 8 * (v : ℝ) * Real.log (2 * (Fintype.card Y : ℝ)) := by
  let K := (Fintype.card Y : ℝ)
  have hK : 1 ≤ K := by dsimp [K]; exact_mod_cast Fintype.card_pos
  have hK₀ : 0 < K := by linarith
  have hlhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlK : Real.log (2 * K) ≥ Real.log 2 := Real.log_le_log (by norm_num) (by linarith)
  by_cases hk : k ≤ v
  · have hkv : (k : ℝ) ≤ v := by exact_mod_cast hk
    have h := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ Real.log (2 * K) by linarith) (show 0 ≤ (v : ℝ) by positivity)
    change (k : ℝ) ≤ 8 * (v : ℝ) * Real.log (2 * K)
    linarith [show (0 : ℝ) ≤ v by positivity]
  · let B := natarajanTraceBudget k v ((Fintype.card Y) ^ 2)
    have h2 : 2 ^ k ≤ T.card := by
      let f (g : T) (i : Fin k) := bit i (g.val i)
      have hf : Function.Surjective f := by
        intro b
        obtain ⟨g, hg, hfit⟩ := hs b
        exact ⟨⟨g,hg⟩, funext hfit⟩
      simpa [Fintype.card_pi, Fintype.card_coe] using Fintype.card_le_of_surjective f hf
    have hB : (2 : ℝ) ^ k ≤ (B : ℝ) := by exact_mod_cast h2.trans (natarajanTrace_card_le k v T hT)
    have hlog := Real.log_le_log (show 0 < (2 : ℝ) ^ k by positivity) hB
    rw [Real.log_pow] at hlog
    have hLn : 0 < (Fintype.card Y) ^ 2 := pow_pos Fintype.card_pos _
    have hn := log_natarajanTraceBudget_le hv (le_of_lt (lt_of_not_ge hk)) hLn
    push_cast at hn
    have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hv.trans (lt_of_not_ge hk)
    let t := (k : ℝ) / (v : ℝ)
    have ht₀ : 0 < t := div_pos hk' hv'
    have hratio : ((k : ℝ) * K ^ 2) / (v : ℝ) = t * K ^ 2 := by unfold t; ring
    change Real.log (B : ℝ) ≤ (v : ℝ) * (1 + Real.log (((k : ℝ) * K ^ 2) / (v : ℝ))) at hn
    rw [hratio, Real.log_mul ht₀.ne' (pow_pos hK₀ _).ne', Real.log_pow] at hn
    have ht : (k : ℝ) * Real.log 2 ≤ (v : ℝ) * (1 + Real.log t + 2 * Real.log K) :=
      hlog.trans (by simpa only [add_assoc, Nat.cast_ofNat] using hn)
    have hprod : (v : ℝ) * t = k := by unfold t; field_simp
    have htlog := Real.log_le_sub_one_of_pos (show 0 < t / 4 by positivity)
    rw [Real.log_div ht₀.ne' (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at htlog
    have hscaled := mul_le_mul_of_nonneg_left htlog hv'.le
    have hquarter := mul_le_mul_of_nonneg_left hlhalf hk'.le
    have hresult : (k : ℝ) ≤ 8 * ((v : ℝ) * (Real.log 2 + Real.log K)) := by
      nlinarith [hprod]
    change _ ≤ 8 * (v : ℝ) * Real.log (2 * K)
    rw [Real.log_mul (by norm_num) hK₀.ne']
    nlinarith

end LeanPapers.DirectSums.Risk
