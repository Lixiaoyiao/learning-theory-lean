import LeanPapers.DirectSums.Risk.FiniteMenuRestriction
import LeanPapers.DirectSums.Risk.MenuGameReindex
import LeanPapers.DirectSums.Risk.PoolGameRate

/-! Transfer the log-free finite game bound to any precomputed finite menus. -/

open Set
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private theorem mass_map_eq_of_positive_of_injOn {A B : Type*} [Fintype A] [Fintype B]
    (p : Law A) (f : A → B) (hi : Set.InjOn f {a | 0 < p.mass a})
    (a : A) (ha : 0 < p.mass a) : (p.map f).mass (f a) = p.mass a := by
  have he (b : A) : (if f b = f a then p.mass b else 0) = (if b = a then p.mass a else 0) := by
    by_cases hb : b = a
    · simp [hb]
    · by_cases hf : f b = f a
      · have hz : p.mass b = 0 := le_antisymm (le_of_not_gt (fun hn => hb (hi hn ha hf))) (p.mass_nonneg _)
        simp [hb,hf,hz]
      · simp [hb,hf]
  simp only [Law.map]
  simp_rw [he]
  simp

private theorem exists_positive_preimage_of_mass_map_pos {A B : Type*} [Fintype A] [Fintype B]
    (p : Law A) (f : A → B) (b : B) (hb : 0 < (p.map f).mass b) :
    ∃ a, 0 < p.mass a ∧ f a = b := by
  by_contra! h
  have hz : (p.map f).mass b = 0 := by
    simp only [Law.map]
    apply Finset.sum_eq_zero
    intro a _
    by_cases he : f a = b
    · have hm := le_antisymm (le_of_not_gt (fun ha => h a ha he)) (p.mass_nonneg a)
      simp [he,hm]
    · simp [he]
  linarith

/-- The penalty factor on a correctly predicted retained slot. -/
def slotPenalty (γ mass : ℝ) : ℝ := max 0 (1 - γ * mass ^ (-(1/8 : ℝ)))

def slotActive {m : ℕ} {A : Type*} [Fintype A] (p : Fin m → Law A) (i : Fin m) (a : A) : Bool :=
  decide (0 < (p i).mass a)

def weightedSlotComparatorValue {m : ℕ} {A X Y : Type*} [Fintype A]
    (H : Set (X → Y)) (γ : ℝ) (x : Fin m → X) (labels : Fin m → A → Y)
    (p : Fin m → Law A) (ys : Fin m → Option A) : ℝ :=
  sSup ((fun h : X → Y => ∑ i, (ys i).elim 0 (fun a =>
    if h (x i) = labels i a then slotPenalty γ ((p i).mass a) else 0)) '' H)

/-- The original logarithm-free finite-game bound holds for padded slot
labels on arbitrary ambient input and label sets. Inactive slots are neutral. -/
theorem maskedSlotGame_value_le_sqrt {m v : ℕ} {A X Y : Type*} [Fintype A] [Nonempty A]
    {H : Set (X → Y)} (hH : H.Nonempty) (hN : natarajanAtMost H v) (hv : 0 < v) (hvm : v < m)
    (x : Fin m → X) (labels : Fin m → A → Y) (p : Fin m → Law A) (default : A) (defaultLabel : Y)
    (hd : ∀ i, 0 < (p i).mass default) (hLabel : ∀ i, labels i default = defaultLabel)
    (hInj : ∀ i, Set.InjOn (labels i) {a | 0 < (p i).mass a}) :
    let γ := Real.sqrt ((v : ℝ)/m)
    (fixedAlphabetGame A m (fun ys => weightedSlotComparatorValue H γ x labels p
      (neutralizePath (slotActive p) ys))).value ≤ Real.sqrt ((v : ℝ)*m)*poolGameRegretConstant := by
  let γ := Real.sqrt ((v : ℝ)/m)
  obtain ⟨U,W,pool,menu,K,hDef,hPool,hMenu,hK,hKN,hExact,hLift⟩ :=
    exists_finite_menu_restriction hH hN defaultLabel x labels
  let y₀ : ↥W := ⟨defaultLabel,hDef⟩
  letI : Nonempty ↥W := ⟨y₀⟩
  let G := (fun g : ↥U → ↥W => g ∘ pool) '' K
  have hG : G.Nonempty := hK.image _
  have hGN : natarajanAtMost G v := by
    intro k pts hSh
    apply hKN k (pool ∘ pts)
    obtain ⟨b,hDiff,hFit⟩ := hSh
    refine ⟨b,hDiff,fun y => ?_⟩
    obtain ⟨g,⟨f,hf,rfl⟩,hg⟩ := hFit y
    exact ⟨f,hf,hg⟩
  let w (i : Fin m) := (p i).map (menu i)
  have hMenuInj (i : Fin m) : Set.InjOn (menu i) {a | 0 < (p i).mass a} := by
    intro a ha b hb he
    apply hInj i ha hb
    simpa only [hMenu] using congrArg Subtype.val he
  have hMass (i : Fin m) (a : A) (ha : 0 < (p i).mass a) : (w i).mass (menu i a) = (p i).mass a :=
    mass_map_eq_of_positive_of_injOn (p i) (menu i) (hMenuInj i) a ha
  have hw (i : Fin m) : 0 < (w i).mass y₀ := by
    have he : menu i default = y₀ := Subtype.ext ((hMenu i default).trans (hLabel i))
    rw [← he,hMass i default (hd i)]
    exact hd i
  let active := slotActive p
  have hActive (i : Fin m) : ∃ a, active i a = true := ⟨default,decide_eq_true (hd i)⟩
  let toSupport (i : Fin m) (a : {a // active i a = true}) : MenuSupport w i :=
    ⟨menu i a.val,by rw [hMass i a.val (of_decide_eq_true a.property)]; exact of_decide_eq_true a.property⟩
  have hBij (i : Fin m) : Function.Bijective (toSupport i) := by
    constructor
    · intro a b he
      exact Subtype.ext (hMenuInj i (of_decide_eq_true a.property) (of_decide_eq_true b.property)
        (congrArg Subtype.val he))
    · intro b
      obtain ⟨a,ha,he⟩ := exists_positive_preimage_of_mass_map_pos (p i) (menu i) b.val b.property
      exact ⟨⟨a,decide_eq_true ha⟩,Subtype.ext he⟩
  let E (i : Fin m) := Equiv.ofBijective (toSupport i) (hBij i)
  have hE (i : Fin m) (a : {a // active i a = true}) : (E i a).val = menu i a.val := rfl
  let V := weightedSlotComparatorValue H γ x labels p
  let W' := poolComparatorValue w γ G id
  have hScore (ys : Fin m → Option A) (f : X → Y) (g : ↥U → ↥W)
      (hEq : ∀ i a, g (pool i) = menu i a ↔ f (x i) = labels i a) :
      (∑ i, ((neutralizePath active ys) i).elim 0 (fun a =>
        if f (x i) = labels i a then slotPenalty γ ((p i).mass a) else 0)) =
      ∑ i, (((neutralizePath active ys) i).map (menu i)).elim 0
        (fun b => penalizedHit w γ (g ∘ pool) (i,b)) := by
    apply Finset.sum_congr rfl
    intro i _
    cases hy : neutralizePath active ys i with
    | none => simp only [Option.elim_none,Option.map_none]
    | some a =>
      have ha : a ∈ (ys i).filter (active i) := by change a ∈ neutralizePath active ys i; rw [hy]; simp
      have hp : 0 < (p i).mass a := of_decide_eq_true (Option.mem_filter_iff.mp ha).2
      simp only [Option.elim_some,Option.map_some,penalizedHit,Function.comp_apply,hMass i a hp,hp,
        and_true,hEq i a,slotPenalty]
  have hValue (ys : Fin m → Option A) : V (neutralizePath active ys) =
      W' (fun i => ((neutralizePath active ys) i).map (menu i)) := by
    unfold V W' weightedSlotComparatorValue poolComparatorValue
    congr 1
    ext b
    simp only [Set.mem_image]
    constructor
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨g,hg,he⟩ := hExact f hf
      exact ⟨g ∘ pool,⟨g,hg,rfl⟩,(hScore ys f g he).symm⟩
    · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
      obtain ⟨f,hf,he⟩ := hLift g hg
      have hh (i : Fin m) (a : A) : g (pool i) = menu i a ↔ f (x i) = labels i a := by
        rw [Subtype.ext_iff,he,hPool,hMenu]
      exact ⟨f,hf,hScore ys f g hh⟩
  calc
    _ = (fixedAlphabetGame A m (fun ys => W' (fun i => ((neutralizePath active ys) i).map (menu i)))).value := by
      exact congrArg (fun f => (fixedAlphabetGame A m f).value) (funext hValue)
    _ = (activeAlphabetGame A m active hActive (fun ys => W' (fun i => (ys i).map (menu i)))).value :=
      fixedAlphabetGame_neutralPadding_value_eq m active hActive
        (fun ys : Fin m → Option A => W' (fun i => (ys i).map (menu i)))
    _ = (poolGame w y₀ hw id W').value := activeAlphabetGame_value_eq_poolGame w y₀ hw m id active hActive menu E hE W'
    _ ≤ _ := poolComparatorGame_value_le_sqrt hG hGN hv hvm w y₀ hw id

end LeanPapers.DirectSums.Risk
