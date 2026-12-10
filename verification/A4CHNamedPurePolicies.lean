import A4CHNamedPolicyEvents
import A4CHNamedBayesEnvelope

/-! Exact realization of finite pure policies on the named Bayes cells. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {T : Type}

def policyWins (s : PatternPolicy T) (p : BayesPattern T) (i : T) : Bool :=
  decide (p.2 i = p.2 (s p (p.1 i)))

theorem namedPattern_mem_path (Z obs lab : bSet B) (target : T → bSet B) (p : BayesPattern T) (z : bSet B) :
    (z ∈ᴮ namedBayesPattern Z obs lab target p) ≤ z ∈ᴮ Z :=
  (namedFiniteBooleanCell_mem Z _ _ z).le.trans inf_le_left

private theorem bit_true_from_equality {Γ x : B} (hn : Γ ≠ ⊥) (b : Bool)
    (h : Γ ≤ if b then x else xᶜ) (hx : Γ ≤ x) : b = true := by
  cases b
  · have hh : Γ ≤ xᶜ := h
    exact (hn (bot_unique ((le_inf hx hh).trans inf_compl_eq_bot.le))).elim
  · rfl

private theorem row_eq_from_name_eq {Γ : B} (hn : Γ ≠ ⊥) (p : T → T → Bool) (x : T → bSet B)
    (hb : ∀ i j, Γ ≤ if p i j then (x i =ᴮ x j) else (x i =ᴮ x j)ᶜ)
    {i j : T} (h : Γ ≤ x i =ᴮ x j) : p i = p j := by
  funext k
  have step (i j : T) (he : Γ ≤ x i =ᴮ x j) (hi : p i k = true) : p j k = true := by
    have hk : Γ ≤ x i =ᴮ x k := by simpa only [hi,if_true] using hb i k
    exact bit_true_from_equality hn _ (hb j k) (bSet.bv_trans (bSet.bv_symm he) hk)
  cases hi : p i k
  · cases hj : p j k
    · rfl
    · exact (Bool.false_ne_true (hi.symm.trans (step j i (bSet.bv_symm h) hj))).elim
  · exact (step i j h hi).symm

private theorem name_eq_from_row_eq {Γ : B} (hn : Γ ≠ ⊥) (p : T → T → Bool) (x : T → bSet B)
    (hb : ∀ i j, Γ ≤ if p i j then (x i =ᴮ x j) else (x i =ᴮ x j)ᶜ)
    {i j : T} (h : p i = p j) : Γ ≤ x i =ᴮ x j := by
  have hj : p j j = true := bit_true_from_equality hn _ (hb j j) bSet.bv_refl
  have hi : p i j = true := (congrFun h j).trans hj
  simpa only [hi,if_true] using hb i j

private theorem graphAgreement_from_name_eq {Γ : B} (g a b z y w : bSet B)
    (ha : Γ ≤ bSet.pair (bSet.pair a z) y ∈ᴮ g)
    (hb : Γ ≤ bSet.pair (bSet.pair b z) w ∈ᴮ g)
    (he : Γ ≤ y =ᴮ w) : Γ ≤ graphAgreementValue g a b z :=
  le_iSup_of_le y (le_inf ha (bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm he)) bSet.bv_refl hb))

private theorem graphAgreement_to_name_eq {Γ : B} (g a b z y w : bSet B) (hFun : Γ ≤ bSet.is_func g)
    (ha : Γ ≤ bSet.pair (bSet.pair a z) y ∈ᴮ g)
    (hb : Γ ≤ bSet.pair (bSet.pair b z) w ∈ᴮ g)
    (he : Γ ≤ graphAgreementValue g a b z) : Γ ≤ y =ᴮ w :=
  ((le_inf le_rfl he).trans_eq (graphAgreementValue_lookup_eq g a b z y w hFun ha hb)).trans inf_le_right

set_option maxHeartbeats 1350000 in
theorem namedPolicySuccess_on_pattern {Γ : B} (Z obs lab : bSet B)
    (t : T → bSet B) (s : PatternPolicy T) (p : BayesPattern T) (z : bSet B) (i : T)
    (a y : T → bSet B) (hPat : Γ ≤ z ∈ᴮ namedBayesPattern Z obs lab t p)
    (ho : Γ ≤ bSet.is_func obs) (hl : Γ ≤ bSet.is_func lab)
    (hO : ∀ k, Γ ≤ bSet.pair (bSet.pair (t k) z) (a k) ∈ᴮ obs)
    (hL : ∀ k, Γ ≤ bSet.pair (bSet.pair (t k) z) (y k) ∈ᴮ lab) :
    Γ ⊓ (z ∈ᴮ namedPolicySuccess Z obs lab t s (t i)) = if policyWins s p i then Γ else ⊥ := by
  rw [namedPolicySuccess_mem]
  by_cases hb : Γ = ⊥
  · simp only [hb,bot_inf_eq,ite_self]
  have hp := namedBayesPattern_lookup_bits Z obs lab t p z a y hPat ho hl hO hL
  by_cases hw : p.2 i = p.2 (s p (p.1 i))
  · simp only [policyWins,hw,decide_true]
    apply inf_eq_left.mpr
    apply le_iSup_of_le (p,i)
    refine le_inf hPat (le_inf ?_ ?_)
    · exact le_iSup_of_le (a i) (le_inf (hO i) (hO i))
    · let j := s p (p.1 i)
      exact graphAgreement_from_name_eq lab (t i) (t j) z (y i) (y j) (hL i) (hL j)
        (name_eq_from_row_eq hb p.2 y hp.2 hw)
  · simp only [policyWins,hw,decide_false]
    apply bot_unique
    rw [inf_iSup_eq']
    apply iSup_le
    rintro ⟨p',k⟩
    let Δ := Γ ⊓ ((z ∈ᴮ namedBayesPattern Z obs lab t p') ⊓
      (graphAgreementValue obs (t i) (t k) z ⊓ graphAgreementValue lab (t i) (t (s p' (p'.1 k))) z))
    have hΓ : Δ ≤ Γ := inf_le_left
    by_cases hp' : p' = p
    · subst p'
      by_contra! hn
      have hn : Δ ≠ ⊥ := fun he => hn he.le
      have hOeq : Δ ≤ a i =ᴮ a k :=
        graphAgreement_to_name_eq obs (t i) (t k) z (a i) (a k) (hΓ.trans ho)
          (hΓ.trans (hO i)) (hΓ.trans (hO k)) (inf_le_right.trans (inf_le_right.trans inf_le_left))
      have hRow := row_eq_from_name_eq hn p.1 a (fun v w => hΓ.trans (hp.1 v w)) hOeq
      let j := s p (p.1 i)
      have hLab : Δ ≤ graphAgreementValue lab (t i) (t j) z := by
        have ht : Δ ≤ graphAgreementValue lab (t i) (t (s p (p.1 k))) z :=
          inf_le_right.trans (inf_le_right.trans inf_le_right)
        rw [← hRow] at ht
        exact ht
      have hYeq := graphAgreement_to_name_eq lab (t i) (t j) z (y i) (y j) (hΓ.trans hl)
        (hΓ.trans (hL i)) (hΓ.trans (hL j)) hLab
      exact hw (row_eq_from_name_eq hn p.2 y (fun v w => hΓ.trans (hp.2 v w)) hYeq)
    · have hd : Δ ≤ namedDisjointValue (namedBayesPattern Z obs lab t p') (namedBayesPattern Z obs lab t p) :=
        le_top.trans (namedBayesPattern_disjoint Z obs lab t hp')
      exact (le_inf (hd.trans (iInf_le _ z)) (le_inf (inf_le_right.trans inf_le_left) (hΓ.trans hPat))).trans bv_imp_elim

/-- A total named graph can be read at a supplied target and path with
one value on their entire condition, using the maximum principle. -/
def NamedLookupsOn (Γ : B) (X g : bSet B) {T : Type} (t : T → bSet B) : Prop :=
  ∀ z : bSet B, ∃ y : T → bSet B,
    ∀ i, Γ ⊓ (z ∈ᴮ X) ≤ bSet.pair (bSet.pair (t i) z) (y i) ∈ᴮ g

theorem namedLookupsOn_of_function {Γ : B} {X H Y g : bSet B} (t : T → bSet B)
    (hT : ∀ i, Γ ≤ t i ∈ᴮ H) (hG : Γ ≤ bSet.is_function (bSet.prod H X) Y g) :
    NamedLookupsOn Γ X g t := by
  intro z
  have he (i : T) : Γ ⊓ (z ∈ᴮ X) ≤ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ (bSet.pair (bSet.pair (t i) z) y ∈ᴮ g) :=
    (le_inf (inf_le_left.trans ((hG.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ (bSet.pair (t i) z))))
      (bSet.prod_mem (inf_le_left.trans (hT i)) inf_le_right)).trans bv_imp_elim
  have hn (i : T) : ∃ y : bSet B, Γ ⊓ (z ∈ᴮ X) ≤ bSet.pair (bSet.pair (t i) z) y ∈ᴮ g := by
    obtain ⟨y,hy⟩ := bSet.exists_convert (he i) (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
    exact ⟨y,hy.trans inf_le_right⟩
  choose y hy using hn
  exact ⟨y,hy⟩

set_option maxHeartbeats 1550000 in
theorem namedPolicySuccess_eq_pattern_union [Fintype T] {Γ : B} (Z obs lab : bSet B)
    (t : T → bSet B) (s : PatternPolicy T) (i : T)
    (ho : Γ ≤ bSet.is_func obs) (hl : Γ ≤ bSet.is_func lab)
    (hO : NamedLookupsOn Γ Z obs t) (hL : NamedLookupsOn Γ Z lab t) :
    Γ ≤ namedPolicySuccess Z obs lab t s (t i) =ᴮ
      namedIndexedUnion (fun p : BayesPattern T => if policyWins s p i then namedBayesPattern Z obs lab t p else ∅) := by
  apply namedSet_eq_of_mem
  intro z
  let H := namedPolicySuccess Z obs lab t s (t i)
  let E (p : BayesPattern T) := namedBayesPattern Z obs lab t p
  have hSub : (z ∈ᴮ H) ≤ z ∈ᴮ Z := by
    rw [namedPolicySuccess_mem]
    exact iSup_le fun _ => inf_le_left.trans (namedPattern_mem_path ..)
  obtain ⟨a,ha⟩ := hO z
  obtain ⟨y,hy⟩ := hL z
  have hOne (p : BayesPattern T) :
      (Γ ⊓ (z ∈ᴮ E p)) ⊓ (z ∈ᴮ H) = Γ ⊓ (z ∈ᴮ (if policyWins s p i then E p else ∅)) := by
    let Δ := Γ ⊓ (z ∈ᴮ E p)
    have hX : Δ ≤ z ∈ᴮ Z := inf_le_right.trans (namedPattern_mem_path ..)
    have he := namedPolicySuccess_on_pattern Z obs lab t s p z i a y inf_le_right
      (inf_le_left.trans ho) (inf_le_left.trans hl)
      (fun j => (le_inf inf_le_left hX).trans (ha j)) (fun j => (le_inf inf_le_left hX).trans (hy j))
    change Δ ⊓ (z ∈ᴮ H) = _
    change Δ ⊓ (z ∈ᴮ H) = _ at he
    refine he.trans ?_
    have he' : (z ∈ᴮ (∅ : bSet B)) = ⊥ := bot_unique (bSet.bot_of_mem_empty le_rfl)
    cases policyWins s p i
    · simp only [Bool.false_eq_true,if_false,he',inf_bot_eq]
    · rfl
  rw [namedIndexedUnion_mem,inf_iSup_eq',← inf_eq_left.mpr hSub,namedBayesPattern_cover Z obs lab t z]
  rw [inf_iSup_eq',inf_iSup_eq']
  apply iSup_congr
  intro p
  change Γ ⊓ ((z ∈ᴮ H) ⊓ (z ∈ᴮ E p)) = Γ ⊓ (z ∈ᴮ (if policyWins s p i then E p else ∅))
  calc
    _ = (Γ ⊓ (z ∈ᴮ E p)) ⊓ (z ∈ᴮ H) := by ac_rfl
    _ = _ := hOne p

set_option maxHeartbeats 1200000 in
/-- The extension of one pure policy cannot succeed on two different
labels having the same observed training transcript. -/
theorem namedPolicySuccess_disjoint_on_separate {Γ : B} (Z obs lab : bSet B)
    (t : T → bSet B) (s : PatternPolicy T) (u v z : bSet B) (a y : T → bSet B)
    (ho : Γ ≤ bSet.is_func obs) (hl : Γ ≤ bSet.is_func lab)
    (hO : ∀ k, Γ ≤ bSet.pair (bSet.pair (t k) z) (a k) ∈ᴮ obs)
    (hL : ∀ k, Γ ≤ bSet.pair (bSet.pair (t k) z) (y k) ∈ᴮ lab)
    (h1 : Γ ≤ graphAgreementValue obs u v z) (h2 : Γ ≤ (graphAgreementValue lab u v z)ᶜ) :
    (Γ ⊓ (z ∈ᴮ namedPolicySuccess Z obs lab t s u)) ⊓ (z ∈ᴮ namedPolicySuccess Z obs lab t s v) ≤ ⊥ := by
  let P (q : BayesPattern T × T) (u : bSet B) :=
    (z ∈ᴮ namedBayesPattern Z obs lab t q.1) ⊓
      (graphAgreementValue obs u (t q.2) z ⊓ graphAgreementValue lab u (t (s q.1 (q.1.1 q.2))) z)
  rw [namedPolicySuccess_mem,namedPolicySuccess_mem]
  change (Γ ⊓ (⨆ q, P q u)) ⊓ (⨆ q, P q v) ≤ ⊥
  rw [inf_iSup_eq']
  apply iSup_le
  rintro ⟨q,j⟩
  rw [show Γ ⊓ (⨆ r, P r u) = ⨆ r, Γ ⊓ P r u from inf_iSup_eq',iSup_inf_eq']
  apply iSup_le
  rintro ⟨p,i⟩
  let Δ := (Γ ⊓ P (p,i) u) ⊓ P (q,j) v
  change Δ ≤ _
  have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
  have hp : Δ ≤ z ∈ᴮ namedBayesPattern Z obs lab t p := inf_le_left.trans (inf_le_right.trans inf_le_left)
  have hq : Δ ≤ z ∈ᴮ namedBayesPattern Z obs lab t q := inf_le_right.trans inf_le_left
  by_cases h : p = q
  · subst q
    by_contra! hn
    have hn : Δ ≠ ⊥ := fun he => hn he.le
    have hobs := hΓ.trans ho
    have hlab := hΓ.trans hl
    have hg (i : T) := hΓ.trans (hO i)
    have hh (i : T) := hΓ.trans (hL i)
    have hBits := (namedBayesPattern_lookup_bits Z obs lab t p z a y hp hobs hlab hg hh).1
    have hU : Δ ≤ graphAgreementValue obs u (t i) z :=
      inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
    have hV : Δ ≤ graphAgreementValue obs v (t j) z := inf_le_right.trans (inf_le_right.trans inf_le_left)
    have hij : Δ ≤ graphAgreementValue obs (t i) (t j) z :=
      graphAgreementValue_trans obs (t i) v (t j) z hobs
        (graphAgreementValue_trans obs (t i) u v z hobs
          (hU.trans_eq (graphAgreementValue_symm ..)) (hΓ.trans h1)) hV
    have he := graphAgreement_to_name_eq obs (t i) (t j) z (a i) (a j) hobs (hg i) (hg j) hij
    have hRow := row_eq_from_name_eq hn p.1 a hBits he
    have hLabelU : Δ ≤ graphAgreementValue lab u (t (s p (p.1 i))) z :=
      inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
    have hLabelV : Δ ≤ graphAgreementValue lab v (t (s p (p.1 i))) z := by
      rw [hRow]
      exact inf_le_right.trans (inf_le_right.trans inf_le_right)
    have hWrong := graphAgreementValue_trans lab u (t (s p (p.1 i))) v z hlab hLabelU
      (hLabelV.trans_eq (graphAgreementValue_symm ..))
    exact hn (bot_unique ((le_inf hWrong (hΓ.trans h2)).trans inf_compl_eq_bot.le))
  · exact (le_inf ((le_top.trans (namedBayesPattern_disjoint Z obs lab t h)).trans (iInf_le _ z))
      (le_inf hp hq)).trans bv_imp_elim

#print axioms namedPolicySuccess_on_pattern
#print axioms namedPolicySuccess_eq_pattern_union
#print axioms namedPolicySuccess_disjoint_on_separate

end A4CH
