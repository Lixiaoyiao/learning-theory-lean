import LeanPapers.DirectSums.LocalCoverProduct
import Mathlib.Data.ENat.Lattice

/-!
# The exact local-cover profile

The finite-width threshold includes the width-one convention for a class
with no defined labels on a restriction. Failed finite thresholds give
infinite width.
-/

namespace LeanPapers.DirectSums.Lists

universe u v w z

variable {X : Type u} {Y : Type v} {Z : Type w} {V : Type z}

/-- Least width at the specified exponent and support size, before minimization. -/
def ScaledCover (F : PartialClass X Y) (p n k : ℕ) : Prop :=
  ∀ S : Finset X, S.card ≤ n → LocalCover F S k ((n+1)^p)

def Nondegenerate (F : PartialClass X Y) : Prop :=
  ∃ (f : X → Option Y), f ∈ F ∧ ∃ (x : X) (y : Y), f x = some y

theorem LocalCover.mono {F : PartialClass X Y} {S : Finset X} {w c w' c' : ℕ}
    (h : LocalCover F S w c) (hw : w ≤ w') (hc : c ≤ c') :
    LocalCover F S w' c' := by
  obtain ⟨T,hT,hwidth,hfit⟩ := h
  exact ⟨T,hT.trans hc,fun L hL x hx => (hwidth L hL x hx).trans hw,hfit⟩

theorem ScaledCover.monoWidth {F : PartialClass X Y} {p n k l : ℕ}
    (h : ScaledCover F p n k) (hk : k ≤ l) : ScaledCover F p n l :=
  fun S hS => (h S hS).mono hk le_rfl

theorem PolynomialCover.monoWidth {F : PartialClass X Y} {k l : ℕ}
    (h : PolynomialCover F k) (hk : k ≤ l) : PolynomialCover F l := by
  obtain ⟨c,d,h⟩ := h
  exact ⟨c,d,fun S => (h S).mono hk le_rfl⟩

private noncomputable def leastPositive (P : ℕ → Prop) : ℕ∞ := by
  classical
  exact if h : ∃ k, 0 < k ∧ P k then ((Nat.find h : ℕ) : ℕ∞) else ⊤

private theorem leastPositive_ge_one (P : ℕ → Prop) : 1 ≤ leastPositive P := by
  classical
  unfold leastPositive
  split
  · rename_i h
    exact_mod_cast (Nat.find_spec h).1
  · exact le_top

private theorem leastPositive_le {P : ℕ → Prop} (hmono : Monotone P)
    {k : ℕ} (hk : 0 < k) : leastPositive P ≤ (k : ℕ∞) ↔ P k := by
  classical
  unfold leastPositive
  split
  · rename_i h
    exact ⟨fun hle => hmono (ENat.coe_le_coe.mp hle) (Nat.find_spec h).2,
      fun hP => ENat.coe_le_coe.mpr (Nat.find_min' h ⟨hk,hP⟩)⟩
  · rename_i h
    exact ⟨fun hle => False.elim ((not_le_of_gt (ENat.coe_lt_top k)) hle),
      fun hP => False.elim (h ⟨k,hk,hP⟩)⟩

private theorem leastPositive_finite {P : ℕ → Prop} (h : ∃ k, 0 < k ∧ P k) :
    leastPositive P = ((by classical exact Nat.find h : ℕ) : ℕ∞) := by
  classical
  simp [leastPositive, h]

/-- The manuscript's profile `a_p(F,n)`. -/
noncomputable def scaleWidth (F : PartialClass X Y) (p n : ℕ) : ℕ∞ :=
  leastPositive (ScaledCover F p n)

/-- Least unconditional polynomial local-cover width, or infinity. -/
noncomputable def polynomialWidth (F : PartialClass X Y) : ℕ∞ :=
  leastPositive (PolynomialCover F)

theorem one_le_scaleWidth (F : PartialClass X Y) (p n : ℕ) :
    1 ≤ scaleWidth F p n := leastPositive_ge_one _

theorem one_le_polynomialWidth (F : PartialClass X Y) : 1 ≤ polynomialWidth F :=
  leastPositive_ge_one _

theorem scaleWidth_le_iff {F : PartialClass X Y} {p n k : ℕ} (hk : 0 < k) :
    scaleWidth F p n ≤ (k : ℕ∞) ↔ ScaledCover F p n k :=
  leastPositive_le (fun _ _ hle h => h.monoWidth hle) hk

theorem polynomialWidth_le_iff {F : PartialClass X Y} {k : ℕ} (hk : 0 < k) :
    polynomialWidth F ≤ (k : ℕ∞) ↔ PolynomialCover F k :=
  leastPositive_le (fun _ _ hle h => h.monoWidth hle) hk

theorem ExactPolynomialCover.polynomialWidth {F : PartialClass X Y} {k : ℕ}
    (h : ExactPolynomialCover F k) : polynomialWidth F = (k : ℕ∞) := by
  classical
  let H : ∃ v, 0 < v ∧ PolynomialCover F v := ⟨k,h.1,h.2.1⟩
  have hEq : Nat.find H = k :=
    le_antisymm (Nat.find_min' H ⟨h.1,h.2.1⟩) (h.2.2 _ (Nat.find_spec H).1 (Nat.find_spec H).2)
  change leastPositive (PolynomialCover F) = (k : ℕ∞)
  exact (leastPositive_finite H).trans (congrArg (fun n : ℕ => (n : ℕ∞)) hEq)

private theorem polynomial_le_power {c d n p : ℕ} (hn : 0 < n) (hp : c+d ≤ p) :
    c*(n+1)^d ≤ (n+1)^p := by
  have hc : c ≤ (n+1)^c := c.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)
  exact ((Nat.mul_le_mul_right _ hc).trans_eq (pow_add (n+1) c d).symm).trans
    (Nat.pow_le_pow_right (by omega) hp)

theorem PolynomialCover.scaled_from {F : PartialClass X Y} {k : ℕ}
    (h : PolynomialCover F k) :
    ∃ p, ∀ p' ≥ p, ∀ n, 0 < n → ScaledCover F p' n k := by
  obtain ⟨c,d,h⟩ := h
  refine ⟨c+d,?_⟩
  intro p hp n hn S hS
  exact (h S).mono le_rfl ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hS) _)).trans
    (polynomial_le_power hn hp))

private theorem gridCount_le {c d n p : ℕ} (hn : 0 < n) (hp : c + (2*d+1) ≤ p)
    {U : Finset X} {S : Finset Z} (hU : U.card ≤ n) (hS : S.card ≤ n) :
    (c*((U ×ˢ S).card+1)^d)*(n+1) ≤ (n+1)^p := by
  have hSq : (U ×ˢ S).card + 1 ≤ (n+1)^2 := by
    rw [Finset.card_product]
    have h := Nat.mul_le_mul hU hS
    nlinarith
  have he := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hSq d)
  have hh := Nat.mul_le_mul_right (n+1) he
  rw [← pow_mul] at hh
  calc
    _ ≤ c * (n+1)^(2*d) * (n+1) := hh
    _ = c * (n+1)^(2*d+1) := by rw [Nat.mul_assoc, ← pow_succ]
    _ ≤ _ := polynomial_le_power hn hp

private theorem scaled_of_not_least {F : PartialClass X Y} {p n a : ℕ}
    (ha : 1 < a) (H : ∃ k, 0 < k ∧ ScaledCover F p n k)
    (hEq : (by classical exact Nat.find H : ℕ) = a) :
    ∃ U : Finset X, U.card ≤ n ∧ ¬LocalCover F U (a-1) ((n+1)^p) := by
  classical
  by_contra h
  have hmin : a-1 < Nat.find H := by omega
  apply Nat.find_min H hmin
  refine ⟨by omega,?_⟩
  intro U hU
  by_contra hL
  exact h ⟨U,hU,hL⟩

/-- The forward bound underlying the exact profile formula. The exponent can
simultaneously normalize any given finite marginal covers. -/
theorem profile_of_polynomialCover {F : PartialClass X Y} {G : PartialClass Z V} {w a b : ℕ}
    (hF : Nondegenerate F) (hG : Nondegenerate G) (hw : 0 < w)
    (h : PolynomialCover (product F G) w) (ha : PolynomialCover F a) (hb : PolynomialCover G b) :
    ∃ p, 0 < p ∧ ∀ n, 0 < n →
      ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
        scaleWidth F p n = (i : ℕ∞) ∧ scaleWidth G p n = (j : ℕ∞) ∧
        i ≤ min a w ∧ j ≤ min b w ∧ i*j ≤ w := by
  classical
  rcases hF with ⟨f,hf,x,y,hfy⟩
  rcases hG with ⟨g,hg,z,v,hgz⟩
  have hFw := polynomialCover_projectLeft h hg hgz
  have hGw := polynomialCover_projectRight h hf hfy
  obtain ⟨c,d,hCount⟩ := h
  have hFA : PolynomialCover F (min a w) := by
    rcases le_total a w with hle | hle
    · simpa [min_eq_left hle] using ha
    · simpa [min_eq_right hle] using hFw
  have hGB : PolynomialCover G (min b w) := by
    rcases le_total b w with hle | hle
    · simpa [min_eq_left hle] using hb
    · simpa [min_eq_right hle] using hGw
  obtain ⟨pF,hpF⟩ := hFA.scaled_from
  obtain ⟨pG,hpG⟩ := hGB.scaled_from
  let p := pF + pG + c + (2*d+1)
  refine ⟨p,by omega,?_⟩
  intro n hn
  have hA : ∃ k, 0 < k ∧ ScaledCover F p n k := by
    refine ⟨max 1 (min a w), by omega,?_⟩
    exact (hpF p (by omega) n hn).monoWidth (le_max_right _ _)
  have hB : ∃ k, 0 < k ∧ ScaledCover G p n k := by
    refine ⟨max 1 (min b w), by omega,?_⟩
    exact (hpG p (by omega) n hn).monoWidth (le_max_right _ _)
  have haPos : 0 < a := by
    by_contra! ha0
    have haEq : a = 0 := by omega
    obtain ⟨ca,da,hA⟩ := ha
    obtain ⟨T,_,hWidth,hFit⟩ := hA {x}
    obtain ⟨L,hL,hLfit⟩ := hFit f hf
    have hm := hLfit x (Finset.mem_singleton_self _) y hfy
    have hpos := Finset.card_pos.mpr (show (L x).Nonempty from ⟨y,hm⟩)
    have hmax := hWidth L hL x (Finset.mem_singleton_self _)
    omega
  have hbPos : 0 < b := by
    by_contra! hb0
    have hbEq : b = 0 := by omega
    obtain ⟨cb,db,hB⟩ := hb
    obtain ⟨T,_,hWidth,hFit⟩ := hB {z}
    obtain ⟨L,hL,hLfit⟩ := hFit g hg
    have hm := hLfit z (Finset.mem_singleton_self _) v hgz
    have hpos := Finset.card_pos.mpr (show (L z).Nonempty from ⟨v,hm⟩)
    have hmax := hWidth L hL z (Finset.mem_singleton_self _)
    omega
  let i := Nat.find hA
  let j := Nat.find hB
  have hi := (Nat.find_spec hA).1
  have hj := (Nat.find_spec hB).1
  have hile : i ≤ min a w := Nat.find_min' hA ⟨by omega, hpF p (by omega) n hn⟩
  have hjle : j ≤ min b w := Nat.find_min' hB ⟨by omega, hpG p (by omega) n hn⟩
  refine ⟨i,j,hi,hj,leastPositive_finite hA,leastPositive_finite hB,hile,hjle,?_⟩
  by_contra! hbad
  have hi' : 1 < i := by
    by_contra! hi'
    have hie : i = 1 := by omega
    have := hjle.trans (min_le_right _ _)
    rw [hie, one_mul] at hbad
    omega
  have hj' : 1 < j := by
    by_contra! hj'
    have hje : j = 1 := by omega
    have := hile.trans (min_le_right _ _)
    rw [hje, mul_one] at hbad
    omega
  obtain ⟨U,hU,hbadF⟩ := scaled_of_not_least hi' hA rfl
  obtain ⟨S,hS,hbadG⟩ := scaled_of_not_least hj' hB rfl
  have hgrid := gridCount_le (c := c) (d := d) hn (p := p) (by omega) hU hS
  rcases finite_grid hbad (hCount (U ×ˢ S)) with ha | hb
  · exact hbadF (ha.mono le_rfl ((Nat.le_mul_of_pos_right _ (by omega)).trans hgrid))
  · exact hbadG (hb.mono le_rfl ((Nat.mul_le_mul_left _ (Nat.le_succ_of_le hU)).trans hgrid))

/-- Simultaneous marginal scale-width bounds yield a polynomial product cover. -/
theorem polynomialCover_of_scaled {F : PartialClass X Y} {G : PartialClass Z V} {p w : ℕ}
    (h : ∀ n, 0 < n → ∃ i j : ℕ, ScaledCover F p n i ∧ ScaledCover G p n j ∧ i*j ≤ w) :
    PolynomialCover (product F G) w := by
  classical
  refine ⟨(2:ℕ)^(2*p),2*p,?_⟩
  intro S
  let n := S.card + 1
  obtain ⟨i,j,hi,hj,hij⟩ := h n (by omega)
  have hpF : (S.image Prod.fst).card ≤ n := Finset.card_image_le.trans (by omega)
  have hpG : (S.image Prod.snd).card ≤ n := Finset.card_image_le.trans (by omega)
  refine (localCover_product (hi _ hpF) (hj _ hpG)
    (fun q hq => Finset.mem_image_of_mem _ hq)
    (fun q hq => Finset.mem_image_of_mem _ hq)).mono hij ?_
  rw [← pow_add, show p+p = 2*p by omega, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by omega) _
 
/-- Simultaneous product of the two extended-natural width profiles. The shifted
indices range over every positive exponent and every positive support size. -/
noncomputable def productProfile (F : PartialClass X Y) (G : PartialClass Z V) : ℕ∞ :=
  ⨅ p : ℕ, ⨆ n : ℕ, scaleWidth F (p+1) (n+1) * scaleWidth G (p+1) (n+1)

private theorem one_le_productProfile (F : PartialClass X Y) (G : PartialClass Z V) :
    1 ≤ productProfile F G := by
  refine le_iInf (fun p => le_iSup_of_le 0 ?_)
  simpa only [mul_one] using
    mul_le_mul' (one_le_scaleWidth F (p+1) (0+1)) (one_le_scaleWidth G (p+1) (0+1))

private theorem finite_factor_widths {a b : ℕ∞} {k : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a*b ≤ (k : ℕ∞)) :
    ∃ i j : ℕ, a = (i : ℕ∞) ∧ b = (j : ℕ∞) ∧ 0 < i ∧ 0 < j ∧ i*j ≤ k := by
  have hna : a ≠ ⊤ := by
    intro he
    rw [he, ENat.top_mul (ENat.one_le_iff_ne_zero.mp hb)] at h
    exact (not_le_of_gt (ENat.coe_lt_top k)) h
  have hnb : b ≠ ⊤ := by
    intro he
    rw [he, ENat.mul_top (ENat.one_le_iff_ne_zero.mp ha)] at h
    exact (not_le_of_gt (ENat.coe_lt_top k)) h
  lift a to ℕ using hna
  lift b to ℕ using hnb
  refine ⟨a,b,rfl,rfl,?_,?_,?_⟩
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast h

theorem productProfile_le_iff {F : PartialClass X Y} {G : PartialClass Z V} {k : ℕ}
    (hF : Nondegenerate F) (hG : Nondegenerate G) (hk : 0 < k) :
    productProfile F G ≤ (k : ℕ∞) ↔ PolynomialCover (product F G) k := by
  classical
  constructor
  · intro h
    obtain ⟨p,hp⟩ := ENat.exists_eq_iInf
      (fun p : ℕ => ⨆ n : ℕ, scaleWidth F (p+1) (n+1) * scaleWidth G (p+1) (n+1))
    apply polynomialCover_of_scaled (p := p+1)
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      have hprod : scaleWidth F (p+1) (n+1) * scaleWidth G (p+1) (n+1) ≤ (k : ℕ∞) :=
        (le_iSup (fun n : ℕ => scaleWidth F (p+1) (n+1) * scaleWidth G (p+1) (n+1)) n).trans
          (hp.le.trans h)
      obtain ⟨i,j,hi,hj,hip,hjp,hij⟩ :=
        finite_factor_widths (one_le_scaleWidth F _ _) (one_le_scaleWidth G _ _) hprod
      exact ⟨i,j,(scaleWidth_le_iff hip).mp hi.le,(scaleWidth_le_iff hjp).mp hj.le,hij⟩
  · intro h
    rcases hF with ⟨f,hf,x,y,hy⟩
    rcases hG with ⟨g,hg,z,v,hv⟩
    obtain ⟨p,hp,hall⟩ := profile_of_polynomialCover ⟨f,hf,x,y,hy⟩ ⟨g,hg,z,v,hv⟩ hk h
      (polynomialCover_projectLeft h hg hv) (polynomialCover_projectRight h hf hy)
    refine iInf_le_of_le (p-1) (iSup_le fun n => ?_)
    have hp' : p-1+1 = p := by omega
    simp only [hp']
    obtain ⟨i,j,_,_,hi,hj,_,_,hij⟩ := hall (n+1) (by omega)
    rw [hi,hj]
    exact_mod_cast hij

/-- Exact local-profile formula, including infinite widths (Theorem C.4). -/
theorem exact_local_profile {F : PartialClass X Y} {G : PartialClass Z V}
    (hF : Nondegenerate F) (hG : Nondegenerate G) :
    polynomialWidth (product F G) = productProfile F G := by
  apply le_antisymm
  · by_cases ht : productProfile F G = ⊤
    · rw [ht]
      exact le_top
    · lift productProfile F G to ℕ using ht with k hk
      have hkpos : 0 < k := by
        have h := one_le_productProfile F G
        rw [← hk] at h
        exact_mod_cast h
      exact (polynomialWidth_le_iff hkpos).mpr ((productProfile_le_iff hF hG hkpos).mp (by rw [← hk]))
  · by_cases ht : polynomialWidth (product F G) = ⊤
    · rw [ht]
      exact le_top
    · lift polynomialWidth (product F G) to ℕ using ht with k hk
      have hkpos : 0 < k := by
        have h := one_le_polynomialWidth (product F G)
        rw [← hk] at h
        exact_mod_cast h
      exact (productProfile_le_iff hF hG hkpos).mpr ((polynomialWidth_le_iff hkpos).mp (by rw [← hk]))

/-- Necessity in the finite local-cover spectrum theorem. -/
theorem local_spectrum_necessary {F : PartialClass X Y} {G : PartialClass Z V} {a b c : ℕ}
    (hF : Nondegenerate F) (hG : Nondegenerate G)
    (ha : ExactPolynomialCover F a) (hb : ExactPolynomialCover G b)
    (hc : ExactPolynomialCover (product F G) c) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i ≤ a ∧ j ≤ b ∧ max a b ≤ c ∧ c = i*j := by
  classical
  obtain ⟨p,_,hprof⟩ := profile_of_polynomialCover hF hG hc.1 hc.2.1 ha.2.1 hb.2.1
  have hmax : max a b ≤ c := by
    rcases hF with ⟨f,hf,x,y,hy⟩
    rcases hG with ⟨g,hg,z,v,hv⟩
    exact (polynomialCover_bounds ha hb hc hf hy hg hv).1
  by_contra contra
  have strict {n i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hle : i ≤ min a c)
      (hle' : j ≤ min b c) (hij : i*j ≤ c) : i*j < c := by
    by_contra! hweak
    exact contra ⟨i,j,hi,hj,hle.trans (min_le_left _ _),hle'.trans (min_le_left _ _),hmax,by omega⟩
  have hc' : 0 < c-1 := by
    obtain ⟨i,j,hi,hj,_,_,hia,hjb,hij⟩ := hprof 1 (by omega)
    have hp : 0 < i*j := Nat.mul_pos hi hj
    have hs := strict hi hj hia hjb hij (n := 1)
    omega
  have hnew : PolynomialCover (product F G) (c-1) := by
    apply polynomialCover_of_scaled (p := p)
    intro n hn
    obtain ⟨i,j,hi,hj,hs,ht,hia,hjb,hij⟩ := hprof n hn
    have hs' := strict hi hj hia hjb hij (n := n)
    exact ⟨i,j,(scaleWidth_le_iff hi).mp hs.le,(scaleWidth_le_iff hj).mp ht.le,by omega⟩
  have := hc.2.2 (c-1) hc' hnew
  omega

end LeanPapers.DirectSums.Lists
