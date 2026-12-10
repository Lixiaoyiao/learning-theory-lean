import LeanPapers.DirectSums.DelayedBinaryCover
import LeanPapers.DirectSums.FiniteProductProb
import LeanPapers.DirectSums.DirectedCycleColors

/-! Counting the rare configurations that create compatible sunflowers. -/

namespace LeanPapers.DirectSums.Lists.DelayedBinary

open scoped BigOperators

private abbrev Host (s w : ℕ) := Fin s × Fin w
private abbrev Word (s w : ℕ) := Fin s → Fin w

private def wordEmbedding {s w : ℕ} (u : Word s w) : Fin s ↪ Host s w :=
  ⟨fun i => (i,u i),fun _ _ h => congrArg Prod.fst h⟩

private theorem support_injective (s w : ℕ) :
    Function.Injective (fun u : Word s w => support (wordEmbedding u)) := by
  intro x y h
  funext i
  have hx := (mem_support (wordEmbedding x) ((wordEmbedding x) i)).mpr ⟨i,rfl⟩
  change support (wordEmbedding x) = support (wordEmbedding y) at h
  rw [h] at hx
  obtain ⟨j,hj⟩ := (mem_support _ _).mp hx
  have he : j = i := congrArg Prod.fst hj
  subst j
  exact (congrArg Prod.snd hj).symm

private noncomputable def admissibleWords {s w : ℕ} (arc : Fin s → Fin s → Prop)
    (mask : Host s w → Host s w → Bool) (matching : Word s w → Prop) : Finset (Word s w) := by
  classical
  exact Finset.univ.filter (fun u => admissible arc mask (wordEmbedding u) ∧ matching u)

private noncomputable def admissibleSupports {s w : ℕ} (arc : Fin s → Fin s → Prop)
    (mask : Host s w → Host s w → Bool) (matching : Word s w → Prop) : Finset (Finset (Host s w)) :=
  (admissibleWords arc mask matching).image (fun u => support (wordEmbedding u))

private abbrev DirectedPair (l : ℕ) := {p : Fin l × Fin l // p.1 ≠ p.2}

private abbrev BadCode (s w l : ℕ) :=
  (Fin l → Word s w) × (Fin l → Fin s) × (DirectedPair l → Fin s)

private def codeArc {s w l : ℕ} (u : BadCode s w l) (p : DirectedPair l) :
    Host s w × Host s w :=
  (wordEmbedding (u.1 p.val.1) (u.2.2 p), wordEmbedding (u.1 p.val.2) (u.2.1 p.val.2))

private theorem badSunflower_has_code {s w l D : ℕ}
    (arc : Fin s → Fin s → Prop) (mask : Host s w → Host s w → Bool) (matching : Word s w → Prop)
    (hloop : ∀ x, ¬arc x x)
    (hcommon : ∀ E : Finset (Fin s), E.card ≤ D → ∃ x, ∀ y ∈ E, arc y x)
    (hbad : badSunflower mask (admissibleSupports arc mask matching) D l) :
    ∃ u : BadCode s w l, Function.Injective (codeArc u) ∧
      ∀ p, mask (codeArc u p).1 (codeArc u p).2 = true := by
  classical
  obtain ⟨Q,hQ,H,hH,hHcard,hCore,hDis,hCompat⟩ := hbad
  let enum : Fin l ≃ ↑H := (Fintype.equivFinOfCardEq (by simpa using hHcard)).symm
  let P (i : Fin l) := (enum i).val
  have hP (i : Fin l) : P i ∈ H := (enum i).property
  have ha (i : Fin l) : ∃ u : Word s w,
      admissible arc mask (wordEmbedding u) ∧ support (wordEmbedding u) = P i := by
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp (hH (hP i))
    exact ⟨u,(Finset.mem_filter.mp hu).2.1,he⟩
  choose word hword hsupport using ha
  let B (i : Fin l) := wordEmbedding (word i)
  have hCoreIn (i : Fin l) : Q ⊆ support (B i) := (hsupport i).symm ▸ hCore _ (hP i)
  have hB (i : Fin l) (x : Host s w) (hx : x ∈ P i) : ∃ k, B i k = x :=
    (mem_support _ _).mp ((hsupport i).symm ▸ hx)
  have hChoose (i : Fin l) : ∃ z : Fin s, B i z ∉ Q ∧ ∀ q ∈ Q, mask q (B i z) = false := by
    let E := Finset.univ.filter (fun j => B i j ∈ Q)
    have he : E.card ≤ Q.card := Finset.card_le_card_of_injOn (B i)
      (fun x hx => (Finset.mem_filter.mp hx).2) (B i).injective.injOn
    obtain ⟨z,hz⟩ := hcommon E (he.trans hQ)
    have hn : B i z ∉ Q := fun h => hloop _ (hz _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    refine ⟨z,hn,fun q hq => ?_⟩
    obtain ⟨k,rfl⟩ := hB i q (hCore _ (hP i) hq)
    have hk : k ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩
    have hne : k ≠ z := fun h => hn (h ▸ hq)
    exact (hword i k z hne).mpr (hz _ hk)
  choose z hzOutside hzMask using hChoose
  have hmz (i : Fin l) : B i (z i) ∈ P i :=
    (hsupport i) ▸ (mem_support (B i) _).mpr ⟨z i,rfl⟩
  have hP_ne {i j : Fin l} (h : i ≠ j) : P i ≠ P j :=
    fun he => h (enum.injective (Subtype.ext he))
  have others {i j : Fin l} (hij : i ≠ j) : B j (z j) ∉ P i := by
    intro hi
    have hdis := hDis (hP i) (hP j) (hP_ne hij)
    exact (Finset.disjoint_left.mp hdis)
      (Finset.mem_sdiff.mpr ⟨hi,hzOutside j⟩) (Finset.mem_sdiff.mpr ⟨hmz j,hzOutside j⟩)
  have hwitness (p : DirectedPair l) :
      ∃ k, B p.val.1 k ∉ Q ∧ mask (B p.val.1 k) (B p.val.2 (z p.val.2)) = true := by
    let i := p.val.1
    let j := p.val.2
    by_contra! h
    have hzero : ∀ x ∈ P i, mask x (B j (z j)) = false := by
      intro x hx
      obtain ⟨k,rfl⟩ := hB i x hx
      by_cases hxQ : B i k ∈ Q
      · exact hzMask j _ hxQ
      · exact Bool.eq_false_of_not_eq_true (h k hxQ)
    exact hCompat _ (hP i) _ (hP j) _
      ((trace_neg mask).mpr ⟨others p.property,hzero⟩) ((trace_pos mask).mpr (hmz j))
  choose pick hpick hbits using hwitness
  let u : BadCode s w l := (word,z,pick)
  refine ⟨u,?_,hbits⟩
  intro p q h
  have hsecond := congrArg Prod.snd h
  change B p.val.2 (z p.val.2) = B q.val.2 (z q.val.2) at hsecond
  have hj : p.val.2 = q.val.2 := by
    by_contra he
    exact others he ((hsecond.symm) ▸ hmz p.val.2)
  have hfirst := congrArg Prod.fst h
  change B p.val.1 (pick p) = B q.val.1 (pick q) at hfirst
  have hi : p.val.1 = q.val.1 := by
    by_contra he
    have hp : B p.val.1 (pick p) ∈ P p.val.1 :=
      (hsupport p.val.1) ▸ (mem_support _ _).mpr ⟨pick p,rfl⟩
    have hq : B q.val.1 (pick q) ∈ P q.val.1 :=
      (hsupport q.val.1) ▸ (mem_support _ _).mpr ⟨pick q,rfl⟩
    have hd := hDis (hP p.val.1) (hP q.val.1) (hP_ne he)
    exact (Finset.disjoint_left.mp hd) (Finset.mem_sdiff.mpr ⟨hp,hpick p⟩)
      (Finset.mem_sdiff.mpr ⟨hfirst.symm ▸ hq,hpick p⟩)
  exact Subtype.ext (Prod.ext hi hj)


private theorem card_directedPair (l : ℕ) : Fintype.card (DirectedPair l) = l*(l-1) := by
  classical
  let same := {p : Fin l × Fin l // p.1 = p.2}
  let e : same ≃ Fin l :=
    ⟨fun p => p.val.1,fun i => ⟨(i,i),rfl⟩,fun p => Subtype.ext (Prod.ext rfl p.property),fun _ => rfl⟩
  have he : Fintype.card same = l := (Fintype.card_congr e).trans (Fintype.card_fin _)
  rw [show Fintype.card (DirectedPair l) = Fintype.card (Fin l × Fin l) - Fintype.card same
    from Fintype.card_subtype_compl (fun p : Fin l × Fin l => p.1 = p.2),he,
    Fintype.card_prod,Fintype.card_fin,Nat.mul_sub,Nat.mul_one]

private theorem card_badCode (s w l : ℕ) :
    Fintype.card (BadCode s w l) = w^(s*l) * (s^l * s^(l*(l-1))) := by
  unfold BadCode
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun (α := DirectedPair l),card_directedPair]
  simp [Word,pow_mul]

private abbrev Random (s w m palette : ℕ) := Host s w × Host s w → Fin m × Fin palette

private def sparseMask {s w m palette : ℕ} (z : Fin m) (r : Random s w m palette)
    (x y : Host s w) : Bool :=
  decide ((r (x,y)).1 = z)

private def pairColors {s w m palette : ℕ} (r : Random s w m palette)
    (x y : Host s w) : Fin palette :=
  (r (x,y)).2

private def matchesColors {s w m palette : ℕ} (template : Fin s → Fin s → Fin palette)
    (r : Random s w m palette) (u : Word s w) : Prop :=
  ∀ i j, pairColors r (wordEmbedding u i) (wordEmbedding u j) = template i j

private theorem prob_admissible_word_lower {s w m palette : ℕ} {zero one : Fin m}
    (default : Fin palette) (hne : one ≠ zero) (arc : Fin s → Fin s → Prop)
    (template : Fin s → Fin s → Fin palette) (u : Word s w) :
    1 / ((m : ℝ)*(palette : ℝ))^(s*s) ≤
      finiteProb (fun r => u ∈ admissibleWords arc (sparseMask zero r) (matchesColors template r)) := by
  classical
  letI : Nonempty (Fin m × Fin palette) := ⟨zero,default⟩
  let E := (wordEmbedding u).prodMap (wordEmbedding u)
  let entries (ij : Fin s × Fin s) : Finset (Fin m × Fin palette) :=
    {(if arc ij.1 ij.2 then one else zero,template ij.1 ij.2)}
  have hRect := finiteProb_rectangular E entries
  simp only [entries,Finset.card_singleton,Nat.cast_one,Finset.prod_const_one,
    Fintype.card_fin,Fintype.card_prod,Nat.cast_mul] at hRect
  rw [← hRect]
  apply finiteProb_mono
  intro r hr
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_,?_⟩
  · intro i j _
    have hij := congrArg Prod.fst (Finset.mem_singleton.mp (hr (i,j)))
    change (r (wordEmbedding u i,wordEmbedding u j)).1 = (if arc i j then one else zero) at hij
    by_cases hh : arc i j <;> simp [sparseMask,hh,hij,hne]
  · intro i j
    exact congrArg Prod.snd (Finset.mem_singleton.mp (hr (i,j)))

private theorem prob_bad_sunflower_upper {s w m palette l D : ℕ} (zero : Fin m)
    (default : Fin palette) (arc : Fin s → Fin s → Prop) (hloop : ∀ x, ¬arc x x)
    (hcommon : ∀ E : Finset (Fin s), E.card ≤ D → ∃ x, ∀ y ∈ E, arc y x)
    (template : Fin s → Fin s → Fin palette) :
    finiteProb (fun r : Random s w m palette => badSunflower (sparseMask zero r)
      (admissibleSupports arc (sparseMask zero r) (matchesColors template r)) D l) ≤
      (w : ℝ)^(s*l) * ((s : ℝ)^l * (s : ℝ)^(l*(l-1))) / (m : ℝ)^(l*(l-1)) := by
  classical
  letI : Nonempty (Fin m × Fin palette) := ⟨zero,default⟩
  let event (u : BadCode s w l) (r : Random s w m palette) :=
    Function.Injective (codeArc u) ∧ ∀ p, (r (codeArc u p)).1 = zero
  have hIncl := finiteProb_mono (P := fun r => badSunflower (sparseMask zero r)
    (admissibleSupports arc (sparseMask zero r) (matchesColors template r)) D l)
    (Q := fun r => ∃ u, event u r) (fun r h => by
      obtain ⟨u,hi,hu⟩ := badSunflower_has_code arc (sparseMask zero r)
        _ hloop hcommon h
      exact ⟨u,hi,fun p => by simpa [sparseMask] using hu p⟩)
  have hOne (u : BadCode s w l) : finiteProb (event u) ≤ 1 / (m : ℝ)^(l*(l-1)) := by
    by_cases hu : Function.Injective (codeArc u)
    · let E : DirectedPair l ↪ Host s w × Host s w := ⟨codeArc u,hu⟩
      let allowed := ({zero} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin palette))
      have hv := finiteProb_rectangular E (fun _ => allowed)
      have hEq : event u = (fun r => ∀ p, r (E p) ∈ allowed) := by
        funext r
        simp only [event,hu,true_and,allowed,Finset.mem_product,Finset.mem_univ,and_true,
          Finset.mem_singleton,E,Function.Embedding.coeFn_mk]
      rw [hEq,hv,card_directedPair]
      simp only [allowed,Finset.card_product,Finset.card_singleton,Finset.card_univ,one_mul,
        Fintype.card_fin,Finset.prod_const,Finset.card_univ,Fintype.card_prod,Nat.cast_mul,mul_pow]
      rw [card_directedPair]
      have hpalette : (0 : ℝ) < palette := by exact_mod_cast
        (Nat.zero_lt_of_lt default.isLt)
      nth_rw 1 [show (palette : ℝ)^(l*(l-1)) =
        (1 : ℝ) * (palette : ℝ)^(l*(l-1)) from (one_mul _).symm]
      rw [mul_div_mul_right _ _ (pow_ne_zero _ hpalette.ne')]
    · rw [show event u = (fun _ => False) by ext r; simp [event,hu]]
      simp [finiteProb]
  refine hIncl.trans ((finiteProb_union_bound event).trans ((Finset.sum_le_sum
    (fun u _ => hOne u)).trans_eq ?_))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_badCode]
  push_cast
  ring

private theorem choose_sparse_parameters (p s palette : ℕ) (hs : p+2 ≤ s) (hPal : 0 < palette) :
    ∃ m k l : ℕ, 2 ≤ m ∧
      (((s*m^k+1)^p * ((s*l)^(p+2) * (s*m^k)^(s-(p+2))) : ℕ) : ℝ) +
        ((m^k : ℕ) : ℝ)^s *
          (((m^k : ℕ) : ℝ)^(s*l) * ((s : ℝ)^l * (s : ℝ)^(l*(l-1))) /
            (m : ℝ)^(l*(l-1))) <
        ((m^k : ℕ) : ℝ)^s * (1 / ((m : ℝ)*(palette : ℝ))^(s*s)) := by
  let k := s*s+1
  let l := k*s+k+1
  let E := k*s-k
  have hk : 0 < k := by dsimp [k]; omega
  have hs₁ : 1 ≤ s := by omega
  have hks : k ≤ k*s := by simpa using Nat.mul_le_mul_left k hs₁
  have hE : E+k = k*s := Nat.sub_add_cancel hks
  have hfloor : k*(p+(s-(p+2))) ≤ E := by
    have h : p+(s-(p+2)) ≤ s-1 := by omega
    exact (Nat.mul_le_mul_left _ h).trans_eq (by dsimp [E]; rw [Nat.mul_sub,Nat.mul_one])
  have hArcs : k*(s*l)+k ≤ l*(l-1) := by
    have h_l : l-1 = k*s+k := by dsimp [l]
    calc
      _ = l*(k*s)+k := by ring
      _ ≤ l*(k*s)+l*k := Nat.add_le_add_left (by
        have h := Nat.mul_le_mul_right k (show 1 ≤ l by dsimp [l]; omega)
        simpa using h) _
      _ = l*(l-1) := by
        rw [h_l]
        exact (Nat.mul_add l (k*s) k).symm
  let C := (s+1)^p * ((s*l)^(p+2) * s^(s-(p+2)))
  let A := s^l * s^(l*(l-1))
  let P := palette^(s*s)
  let m := (C+A)*P+2
  have hm : 2 ≤ m := by dsimp [m]; omega
  refine ⟨m,k,l,hm,?_⟩
  push_cast
  let t : ℝ := m
  have ht : 1 ≤ t := by change (1 : ℝ) ≤ (m : ℝ); exact_mod_cast (show 1 ≤ m by omega)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have htK : 1 ≤ t^k := one_le_pow₀ ht
  have hmx : (s : ℝ)*t^k+1 ≤ ((s : ℝ)+1)*t^k := by rw [add_mul,one_mul]; linarith
  have hscale : ((s : ℝ)*t^k+1)^p *
      (((s : ℝ)*l)^(p+2) * ((s : ℝ)*t^k)^(s-(p+2))) ≤ (C : ℝ) * t^E := by
    calc
      _ ≤ (((s : ℝ)+1)*t^k)^p *
          (((s : ℝ)*l)^(p+2) * ((s : ℝ)*t^k)^(s-(p+2))) := by
        gcongr
      _ = (C : ℝ) * t^(k*(p+(s-(p+2)))) := by
        dsimp [C]
        push_cast
        simp only [mul_pow,pow_mul,pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hfloor) (by positivity)
  have hRare : (t^k)^(s*l) * ((s : ℝ)^l * (s : ℝ)^(l*(l-1))) /
      t^(l*(l-1)) ≤ (A : ℝ) / t^k := by
    dsimp [A]
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [← pow_mul]
    calc
      _ = ((s : ℝ)^l * (s : ℝ)^(l*(l-1))) * t^(k*(s*l)+k) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hArcs) (by positivity)
  have hDivide : (t^k)^s = t^E*t^k := by rw [← pow_mul,← pow_add,hE]
  have hBadWeighted : (t^k)^s * ((t^k)^(s*l) * ((s : ℝ)^l * (s : ℝ)^(l*(l-1))) /
      t^(l*(l-1))) ≤ (A : ℝ)*t^E := by
    calc
      _ ≤ (t^k)^s * ((A : ℝ) / t^k) := mul_le_mul_of_nonneg_left hRare (by positivity)
      _ = _ := by rw [hDivide]; field_simp
  have hp : (0 : ℝ) < (palette : ℝ) := by exact_mod_cast hPal
  have hPR : (0 : ℝ) < (P : ℝ) := by
    dsimp [P]
    push_cast
    positivity
  have hGoodWeighted : (t^k)^s * (1 / (t*(palette : ℝ))^(s*s)) = (t/(P : ℝ))*t^E := by
    rw [mul_pow,hDivide,show k = s*s+1 from rfl,pow_succ]
    dsimp [P]
    push_cast
    field_simp
  change ((s : ℝ)*t^k+1)^p * (((s : ℝ)*l)^(p+2)*((s : ℝ)*t^k)^(s-(p+2))) +
      (t^k)^s * ((t^k)^(s*l) * ((s : ℝ)^l * (s : ℝ)^(l*(l-1))) / t^(l*(l-1))) <
      (t^k)^s * (1 / (t*(palette : ℝ))^(s*s))
  rw [hGoodWeighted]
  apply lt_of_le_of_lt (add_le_add hscale hBadWeighted)
  rw [← add_mul]
  apply mul_lt_mul_of_pos_right _ (pow_pos ht0 _)
  apply (lt_div_iff₀ hPR).mpr
  change ((C : ℝ)+(A : ℝ)) * (P : ℝ) < (m : ℝ)
  exact_mod_cast (show (C+A)*P < m by dsimp [m]; omega)


private theorem exists_colored_frame (T p palette : ℕ) (hPal : 0 < palette) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (mask : X → X → Bool) (color : X → X → Fin palette)
      (family : Finset (Finset X)),
      Nondegenerate (conceptClass mask family) ∧
      (∀ S : Finset X, S.card ≤ T → S.Nonempty → LocalCover (conceptClass mask family) S 1
        (2*S.card)) ∧
      (¬LocalCover (conceptClass mask family) Finset.univ 1 ((Fintype.card X+1)^p)) ∧
      (∀ (S : Finset (X × Bool)), S.Nonempty → Represents (conceptClass mask family) S →
        (∃ r ∈ S, ∀ t ∈ S, prediction mask r t.1 = t.2) ∨
        ∀ c : Fin palette, ∃ r ∈ S, ∃ t ∈ S, color r.1 t.1 = c) := by
  classical
  let D := p+1
  obtain ⟨W,hW,_,out,hloop,hclosed,hcommon⟩ :=
    exists_finite_largeGirth_commonOutNeighbor (max T (2*palette)) D
  letI := hW
  let s := Fintype.card W
  let e : Fin s ≃ W := (Fintype.equivFin W).symm
  let arc (x y : Fin s) := out (e x) (e y)
  have hloop' (x : Fin s) : ¬arc x x := hloop _
  have hclosed' (n) (hn : 0 < n) (hT : n ≤ T) (x : Fin s) : ¬SeedWalk arc n x x :=
    fun h => hclosed n hn (hT.trans (le_max_left _ _)) (e x) (h.map e (fun _ _ hx => hx))
  have hcommon' (S : Finset (Fin s)) (hS : S.card ≤ D) :
      ∃ z, ∀ x ∈ S, arc x z := by
    have hs' : (S.map e.toEmbedding).card ≤ D := by simpa using hS
    obtain ⟨z,hz⟩ := hcommon (S.map e.toEmbedding) hs'
    refine ⟨e.symm z,fun x hx => ?_⟩
    simpa [arc] using hz (e x) (Finset.mem_map_of_mem _ hx)
  have hs : p+2 ≤ s := by
    by_contra! h
    obtain ⟨z,hz⟩ := hcommon' Finset.univ (by simpa [D] using (show s ≤ D by omega))
    exact hloop' z (hz z (Finset.mem_univ _))
  obtain ⟨m,k,l,hm,hnum⟩ := choose_sparse_parameters p s palette hs hPal
  let defCol : Fin palette := ⟨0,hPal⟩
  let template := distanceColor arc defCol
  let w := m^k
  let zero : Fin m := ⟨0,by omega⟩
  let one : Fin m := ⟨1,by omega⟩
  have hne : one ≠ zero := by intro h; exact (by decide : 1 ≠ 0) (congrArg Fin.val h)
  let Y := Host s w
  letI : Nonempty (Random s w m palette) := ⟨fun _ => (zero,defCol)⟩
  let f (r : Random s w m palette) := admissibleWords arc (sparseMask zero r) (matchesColors template r)
  let bad (r : Random s w m palette) := badSunflower (sparseMask zero r)
    (admissibleSupports arc (sparseMask zero r) (matchesColors template r)) D l
  let M := s*w
  let threshold := (M+1)^p * ((s*l)^(D+1) * M^(s-(D+1)))
  have hNum : (threshold : ℝ) + (Fintype.card (Word s w) : ℝ) *
        ((w : ℝ)^(s*l) * ((s : ℝ)^l * (s : ℝ)^(l*(l-1))) / (m : ℝ)^(l*(l-1))) <
      (Fintype.card (Word s w) : ℝ) * (1 / ((m : ℝ)*(palette : ℝ))^(s*s)) := by
    simpa [threshold,M,w,D,Word,Fintype.card_fun] using hnum
  obtain ⟨r,hr,hlarge⟩ := exists_good_large_selection f bad
    (prob_admissible_word_lower defCol hne arc template)
    (prob_bad_sunflower_upper zero defCol arc hloop' hcommon' template) hNum
  let mask := sparseMask zero r
  let family := admissibleSupports arc mask (matchesColors template r)
  have hFam : family.card = (f r).card :=
    Finset.card_image_of_injective _ (support_injective s w)
  have hCard : ∀ P ∈ family, P.card = s := by
    intro P hp
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
    simp [support]
  have hReal : ∀ P ∈ family, ∃ e' : Fin s ↪ Y, support e' = P ∧ admissible arc mask e' := by
    intro P hp
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hp
    exact ⟨wordEmbedding u,he,(Finset.mem_filter.mp hu).2.1⟩
  refine ⟨Y,inferInstance,inferInstance,mask,pairColors r,family,?_,
    fun S hS hne => short_cover mask family arc hclosed' hReal S hS hne,?_,?_⟩
  · obtain ⟨P,hP⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt (hFam.symm ▸ hlarge))
    obtain ⟨e',he,_⟩ := hReal P hP
    let i : Fin s := ⟨0,by omega⟩
    exact ⟨trace mask P,⟨P,hP,rfl⟩,e' i,true,
      (trace_pos mask).mpr (he ▸ (mem_support e' _).mpr ⟨i,rfl⟩)⟩
  · intro hcover
    have h := cover_card_lower mask family (show D+1 ≤ s from hs) hCard hr hcover
    have hM : Fintype.card Y = M := by simp [Y,Host,M]
    rw [hM,hFam] at h
    exact (not_le_of_gt hlarge) h


  · intro S hS hRep
    obtain ⟨_,⟨P,hP,rfl⟩,hfit⟩ := hRep
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hP
    have hadm := (Finset.mem_filter.mp hu).2.1
    have hcolor := (Finset.mem_filter.mp hu).2.2
    let chosen := S.filter (fun p => p.2 = true)
    by_cases hpos : chosen.Nonempty
    · letI : Nonempty (↥chosen) := hpos.to_subtype
      have hb (p : ↥chosen) : p.val.2 = true := (Finset.mem_filter.mp p.property).2
      have hS' (p : ↥chosen) : p.val ∈ S := (Finset.mem_filter.mp p.property).1
      have hP' (p : ↥chosen) : p.val.1 ∈ P :=
        (trace_pos mask).mp ((hfit _ (hS' p)).trans (congrArg some (hb p)))
      have hOn (p : ↥chosen) : ∃ i, wordEmbedding u i = p.val.1 :=
        (mem_support _ _).mp (he.symm ▸ hP' p)
      choose loc hloc using hOn
      let error (p q : ↥chosen) := p.val.1 ≠ q.val.1 ∧ mask p.val.1 q.val.1 = false
      by_cases sink : ∃ p : ↥chosen, ∀ q : ↥chosen, ¬error p q
      · obtain ⟨p,hp⟩ := sink
        refine Or.inl ⟨p.val,hS' p,fun t ht => ?_⟩
        cases hval : t.2 with
        | false =>
          have hn := (trace_neg mask).mp ((hfit t ht).trans (congrArg some hval))
          have hneq : t.1 ≠ p.val.1 := fun heq => hn.1 (heq.symm ▸ hP' p)
          simp [prediction,hb,hneq,hn.2 _ (hP' p)]
        | true =>
          by_cases hsame : t.1 = p.val.1
          · simp [prediction,hb,hsame]
          · have hneq : p.val.1 ≠ t.1 := Ne.symm hsame
            have hMask : mask p.val.1 t.1 = true := by
              cases hh : mask p.val.1 t.1
              · exact False.elim (hp ⟨t,Finset.mem_filter.mpr ⟨ht,hval⟩⟩ ⟨hneq,hh⟩)
              · rfl
            simp [prediction,hb,hsame,hMask]
      · push Not at sink
        obtain ⟨n,hn,_,p,cycle⟩ := SeedWalk.exists_short_closed (R := error) sink
        cases n with
        | zero => omega
        | succ n =>
          refine Or.inr (fun c => ?_)
          have hMap (x y : ↥chosen) (h : error x y) : arc (loc x) (loc y) := by
            have hne' : loc x ≠ loc y := fun hEq => h.1 ((hloc x).symm.trans
              ((congrArg (wordEmbedding u) hEq).trans (hloc y)))
            exact (hadm _ _ hne').mp (by simpa only [hloc] using h.2)
          have hg (v) (hv : 0 < v) (hv' : v ≤ 2*palette) (x) : ¬SeedWalk arc v x x :=
            fun h => hclosed v hv (hv'.trans (le_max_right _ _)) (e x)
              (h.map e (fun _ _ hh => hh))
          obtain ⟨q,_,hq⟩ := closed_walk_has_distance_colors defCol c loc hMap hg cycle
          have hpair := (hcolor (loc p) (loc q)).trans hq
          exact ⟨p.val,hS' p,q.val,hS' q,by simpa only [hloc] using hpair⟩
    · obtain ⟨r,hrS⟩ := hS
      have hFalse (t : Y × Bool) (ht : t ∈ S) : t.2 = false := by
        cases ht' : t.2
        · rfl
        · exact False.elim (hpos ⟨t,Finset.mem_filter.mpr ⟨ht,ht'⟩⟩)
      exact Or.inl ⟨r,hrS,fun t ht => by simp [prediction,hFalse _ hrS,hFalse _ ht]⟩

/-- Arbitrarily delayed binary blocks, enriched with a palette that every
sample with no consistent one-record prediction can route through two
actual records. -/
theorem exists_colored_delayed_binary (T p palette : ℕ) (hPal : 0 < palette) :
    ∃ (X : Type) (_ : Fintype X) (F : PartialClass X Bool)
      (predict : X × Bool → X → Bool) (color : X → X → Fin palette),
      Nondegenerate F ∧
      (∀ S : Finset X, S.card ≤ T → S.Nonempty → LocalCover F S 1 (2*S.card)) ∧
      (¬LocalCover F Finset.univ 1 ((Fintype.card X+1)^p)) ∧
      (∀ (S : Finset (X × Bool)), S.Nonempty → Represents F S →
        (∃ r ∈ S, ∀ t ∈ S, predict r t.1 = t.2) ∨
        ∀ c : Fin palette, ∃ r ∈ S, ∃ t ∈ S, color r.1 t.1 = c) := by
  obtain ⟨X,hX,hDX,mask,color,family,hF,hS,hH,hRoute⟩ := exists_colored_frame T p palette hPal
  letI := hDX
  exact ⟨X,hX,conceptClass mask family,prediction mask,color,hF,hS,hH,hRoute⟩

/-- The uncolored delayed obstruction is a specialization to a one-color palette. -/
theorem exists_delayed_binary (T p : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (F : PartialClass X Bool),
      Nondegenerate F ∧
      (∀ S : Finset X, S.card ≤ T → S.Nonempty → LocalCover F S 1 (2*S.card)) ∧
      ¬LocalCover F Finset.univ 1 ((Fintype.card X+1)^p) := by
  obtain ⟨X,hX,F,_,_,hF,hS,hH,_⟩ := exists_colored_delayed_binary T p 1 Nat.one_pos
  exact ⟨X,hX,F,hF,hS,hH⟩

end LeanPapers.DirectSums.Lists.DelayedBinary
