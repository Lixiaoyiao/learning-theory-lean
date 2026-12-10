import LeanPapers.DirectSums.DS
import LeanPapers.DirectSums.Risk.NatarajanTraceBound
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Group

/-! The coset-to-pseudocube step in the construction of Brukhim, Carmon,
Dinur, Moran, and Yehudayoff. The group hypotheses state replacement and
absence of two-coloured squares directly on the cosets. -/

open scoped Classical

namespace LeanPapers.DirectSums

noncomputable section

variable {G : Type*} [Group G] {d : ℕ}

/-- For two coordinates, the two cross corners of a rectangle in the
coset incidences cannot coexist with distinct opposite corners. -/
def CosetRectangleFree (H : Fin d → Subgroup G) : Prop :=
  ∀ (i j : Fin d), i ≠ j → ∀ (g h a b : G),
    (g : G ⧸ H i) = a → (g : G ⧸ H j) = b →
    (h : G ⧸ H i) = b → (h : G ⧸ H j) = a →
    (g : G ⧸ H i) = h ∨ (g : G ⧸ H j) = h

/-- With commuting retractions, a two-colour rectangle would produce a
commuting pair of nonidentity elements in the opposing kernels. -/
theorem cosetRectangleFree_of_retractions (H : Fin d → Subgroup G)
    (p : Fin d → G →* G) (hInto : ∀ i g, p i g ∈ H i)
    (hFix : ∀ i g, g ∈ H i → p i g = g)
    (hComm : ∀ i j g, p i (p j g) = p j (p i g))
    (hKernel : ∀ i j : Fin d, i ≠ j → ∀ a b : G,
      a ∈ H i → b ∈ H j → p j a = 1 → p i b = 1 → a ≠ 1 → b ≠ 1 → a*b ≠ b*a) :
    CosetRectangleFree H := by
  intro i j hij g h a b hga hgb hhb hha
  by_contra! hOpp
  let a' := g⁻¹*a
  let b' := g⁻¹*b
  let h' := g⁻¹*h
  have ha : a' ∈ H i := QuotientGroup.eq.mp hga
  have hb : b' ∈ H j := QuotientGroup.eq.mp hgb
  have hha' : a'⁻¹*h' ∈ H j := by
    simpa [a',h'] using QuotientGroup.eq.mp hha.symm
  have hhb' : b'⁻¹*h' ∈ H i := by
    simpa [b',h'] using QuotientGroup.eq.mp hhb.symm
  have hna : a' ∉ H j := fun hm =>
    hOpp.2 ((QuotientGroup.eq.mpr hm).trans hha.symm)
  have hnb : b' ∉ H i := fun hm =>
    hOpp.1 ((QuotientGroup.eq.mpr hm).trans hhb.symm)
  have hPa := hInto j a'
  have hPb := hInto i b'
  have hPai : p j a' ∈ H i := by
    have he := hComm i j a'
    rw [hFix i a' ha] at he
    exact he ▸ hInto i (p j a')
  have hPbj : p i b' ∈ H j := by
    have he := hComm j i b'
    rw [hFix j b' hb] at he
    exact he ▸ hInto j (p i b')
  let A := a'*(p j a')⁻¹
  let B := b'*(p i b')⁻¹
  let y := p j a'*(a'⁻¹*h')
  let x := p i b'*(b'⁻¹*h')
  have hA : A ∈ H i := (H i).mul_mem ha ((H i).inv_mem hPai)
  have hB : B ∈ H j := (H j).mul_mem hb ((H j).inv_mem hPbj)
  have hAz : p j A = 1 := by simp [A,hFix j (p j a') hPa]
  have hBz : p i B = 1 := by simp [B,hFix i (p i b') hPb]
  have hAne : A ≠ 1 := fun he => hna ((mul_inv_eq_one.mp he : a' = p j a').symm ▸ hPa)
  have hBne : B ≠ 1 := fun he => hnb ((mul_inv_eq_one.mp he : b' = p i b').symm ▸ hPb)
  have hy : y ∈ H j := (H j).mul_mem hPa hha'
  have hx : x ∈ H i := (H i).mul_mem hPb hhb'
  have heq : A*y = B*x := by dsimp [A,B,x,y]; group
  have hy' : y = B*p j x := by
    simpa only [map_mul,hAz,one_mul,hFix j y hy,hFix j B hB] using congrArg (p j) heq
  have hx' : x = A*p i y := by
    simpa only [map_mul,hBz,one_mul,hFix i x hx,hFix i A hA] using (congrArg (p i) heq).symm
  have hSame : p i y = p j x := by
    rw [hy',map_mul,hBz,one_mul,hComm i j x,hFix i x hx]
  have hab : A*B*p j x = B*A*p j x := by
    calc
      A*B*p j x = A*y := by rw [hy',mul_assoc]
      _ = B*x := heq
      _ = B*A*p j x := (congrArg (B*·) (hx'.trans (congrArg (A*·) hSame))).trans
        (mul_assoc B A (p j x)).symm
  exact hKernel i j hij A B hA hB hAz hBz hAne hBne (mul_right_cancel hab)

/-- Kernels are closed under conjugation by any element of the ambient group. -/
def kernelConjugate (p : G →* G) (b : G) (a : p.ker) : p.ker :=
  ⟨b*(a : G)*b⁻¹, by
    show p (b*(a : G)*b⁻¹) = 1
    rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp a.property,mul_one,mul_inv_cancel]⟩

/-- An extra retraction on a deletion kernel rules out rectangles. It
fixes elements coming from the second deletion subgroup and kills their
conjugates by elements outside that subgroup. -/
theorem cosetRectangleFree_of_extraRetractions (H : Fin d → Subgroup G)
    (p : Fin d → G →* G) (hInto : ∀ i g, p i g ∈ H i)
    (hFix : ∀ i g, g ∈ H i → p i g = g)
    (hComm : ∀ i j g, p i (p j g) = p j (p i g))
    (r : ∀ _i j : Fin d, (p j).ker →* G)
    (hRet : ∀ i j : Fin d, i ≠ j → ∀ a : (p j).ker, (a : G) ∈ H i → r i j a = (a : G))
    (hKill : ∀ i j : Fin d, i ≠ j → ∀ (a : (p j).ker) (b : G),
      (a : G) ∈ H i → b ∈ H j → b ∉ H i → r i j (kernelConjugate (p j) b a) = 1) :
    CosetRectangleFree H := by
  apply cosetRectangleFree_of_retractions H p hInto hFix hComm
  intro i j hij a b ha hb hap hbp hane hbne heq
  let x : (p j).ker := ⟨a,hap⟩
  have hbNot : b ∉ H i := fun h => hbne ((hFix i b h).symm.trans hbp)
  have hc : kernelConjugate (p j) b x = x := by
    apply Subtype.ext
    change b*a*b⁻¹ = a
    rw [← heq,mul_inv_cancel_right]
  have hk := hKill i j hij x b ha hb hbNot
  rw [hc,hRet i j hij x ha] at hk
  exact hane hk

private def kernelConjugationHom (p : G →* G) (b : G) : p.ker →* p.ker where
  toFun := kernelConjugate p b
  map_one' := Subtype.ext (by change b*1*b⁻¹ = 1; group)
  map_mul' a c := Subtype.ext (by
    change b*((a : G)*(c : G))*b⁻¹ = (b*(a : G)*b⁻¹)*(b*(c : G)*b⁻¹)
    group)

private theorem kernelConjugate_comp (p : G →* G) (b t : G) (z : p.ker) :
    kernelConjugate p b (kernelConjugate p t z) = kernelConjugate p (b*t) z := by
  apply Subtype.ext
  change b*(t*(z : G)*t⁻¹)*b⁻¹ = (b*t)*(z : G)*(b*t)⁻¹
  group

private def deletionConjugates (p : G →* G) (z : p.ker) (K : Subgroup G) : Set p.ker :=
  (fun t : G => kernelConjugate p t z) '' (K : Set G)

private theorem kernelConjugate_mem_deletionClosure (p : G →* G) (z : p.ker)
    (K : Subgroup G) {t : G} (ht : t ∈ K) {w : p.ker}
    (hw : w ∈ Subgroup.closure (deletionConjugates p z K)) :
    kernelConjugate p t w ∈ Subgroup.closure (deletionConjugates p z K) := by
  let L := Subgroup.closure (deletionConjugates p z K)
  show w ∈ L.comap (kernelConjugationHom p t)
  refine (Subgroup.closure_le (K := L.comap (kernelConjugationHom p t))).2 ?_ hw
  rintro _ ⟨b,hb,rfl⟩
  change kernelConjugate p t (kernelConjugate p b z) ∈ L
  rw [kernelConjugate_comp]
  exact Subgroup.subset_closure ⟨t*b,K.mul_mem ht hb,rfl⟩

private theorem mem_deletionClosure_of_generators (H : Fin d → Subgroup G)
    (p : Fin d → G →* G) (hInto : ∀ i g, p i g ∈ H i)
    (hFix : ∀ i g, g ∈ H i → p i g = g)
    (hComm : ∀ i j g, p i (p j g) = p j (p i g))
    (z : Fin d → G) (hZero : ∀ i, p i (z i) = 1)
    (hKeep : ∀ i j, i ≠ j → p i (z j) = z j)
    {i j : Fin d} (hGen : H i = Subgroup.closure (z '' {k | k ≠ i}))
    (w : (p j).ker) (hw : (w : G) ∈ H i) :
    w ∈ Subgroup.closure (deletionConjugates (p j) ⟨z j,hZero j⟩ (H i ⊓ H j)) := by
  let K := H i ⊓ H j
  let L := Subgroup.closure (deletionConjugates (p j) ⟨z j,hZero j⟩ K)
  let remove (a : G) : (p j).ker := ⟨a*(p j a)⁻¹, by
    show p j (a*(p j a)⁻¹) = 1
    rw [map_mul,map_inv,hFix j (p j a) (hInto j a),mul_inv_cancel]⟩
  have hK (a : G) (ha : a ∈ H i) : p j a ∈ K := by
    refine ⟨?_,hInto j a⟩
    have he := hComm i j a
    rw [hFix i a ha] at he
    exact he ▸ hInto i (p j a)
  have hRem (a : G) (ha : a ∈ H i) : remove a ∈ L := by
    rw [hGen] at ha
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨k,_,rfl⟩ := ha
      by_cases hk : k = j
      · subst k
        apply Subgroup.subset_closure
        refine ⟨1,K.one_mem,?_⟩
        apply Subtype.ext
        simp [kernelConjugate,remove,hZero j]
      · have he : remove (z k) = 1 := by
          apply Subtype.ext
          change z k*(p j (z k))⁻¹ = 1
          rw [hKeep j k (fun h => hk h.symm),mul_inv_cancel]
        rw [he]
        exact L.one_mem
    | one =>
      have he : remove 1 = 1 := by apply Subtype.ext; simp [remove]
      rw [he]
      exact L.one_mem
    | mul a b ha hb ha' hb' =>
      have hConj := kernelConjugate_mem_deletionClosure (p j) ⟨z j,hZero j⟩ K
        (hK a (hGen.symm ▸ ha)) hb'
      have he : remove (a*b) = remove a * kernelConjugate (p j) (p j a) (remove b) := by
        apply Subtype.ext
        change (a*b)*(p j (a*b))⁻¹ = (a*(p j a)⁻¹) * ((p j a)*(b*(p j b)⁻¹)*(p j a)⁻¹)
        rw [map_mul]
        group
      rw [he]
      exact L.mul_mem ha' hConj
    | inv a ha ha' =>
      have hConj := kernelConjugate_mem_deletionClosure (p j) ⟨z j,hZero j⟩ K
        (K.inv_mem (hK a (hGen.symm ▸ ha))) (L.inv_mem ha')
      have he : remove a⁻¹ = kernelConjugate (p j) (p j a)⁻¹ (remove a)⁻¹ := by
        apply Subtype.ext
        change a⁻¹*(p j a⁻¹)⁻¹ = (p j a)⁻¹*(a*(p j a)⁻¹)⁻¹*((p j a)⁻¹)⁻¹
        rw [map_inv]
        group
      rw [he]
      exact hConj
  have he : remove w = w := by
    apply Subtype.ext
    change (w:G)*(p j w)⁻¹ = (w:G)
    rw [MonoidHom.mem_ker.mp w.property,inv_one,mul_one]
  exact he ▸ hRem w hw

/-- It suffices to give the extra retraction equations on conjugates of
each deleted generator. The remaining kernel equations follow by closure. -/
theorem cosetRectangleFree_of_deletionGeneratorRetractions (H : Fin d → Subgroup G)
    (p : Fin d → G →* G) (hInto : ∀ i g, p i g ∈ H i)
    (hFix : ∀ i g, g ∈ H i → p i g = g)
    (hComm : ∀ i j g, p i (p j g) = p j (p i g))
    (z : Fin d → G) (hZero : ∀ i, p i (z i) = 1)
    (hKeep : ∀ i j, i ≠ j → p i (z j) = z j)
    (hGen : ∀ i, H i = Subgroup.closure (z '' {k | k ≠ i}))
    (r : ∀ _i j : Fin d, (p j).ker →* G)
    (hRet : ∀ i j : Fin d, i ≠ j → ∀ t ∈ H j, t ∈ H i →
      r i j (kernelConjugate (p j) t ⟨z j,hZero j⟩) = (kernelConjugate (p j) t ⟨z j,hZero j⟩ : G))
    (hKill : ∀ i j : Fin d, i ≠ j → ∀ t ∈ H j, t ∉ H i →
      r i j (kernelConjugate (p j) t ⟨z j,hZero j⟩) = 1) :
    CosetRectangleFree H := by
  apply cosetRectangleFree_of_extraRetractions H p hInto hFix hComm r
  · intro i j hij a ha
    have hm := mem_deletionClosure_of_generators H p hInto hFix hComm z hZero hKeep (hGen i) a ha
    refine Subgroup.closure_induction (p := fun x _ => r i j x = (x:G)) ?_ ?_ ?_ ?_ hm
    · rintro x ⟨t,ht,rfl⟩
      exact hRet i j hij t ht.2 ht.1
    · exact map_one _
    · intro x y _ _ hx hy
      rw [map_mul,hx,hy]; rfl
    · intro x _ hx
      rw [map_inv,hx]; rfl
  · intro i j hij a b ha hb hbNot
    have hm := mem_deletionClosure_of_generators H p hInto hFix hComm z hZero hKeep (hGen i) a ha
    change (r i j).comp (kernelConjugationHom (p j) b) a = 1
    apply MonoidHom.mem_ker.mp
    refine (Subgroup.closure_le (K := ((r i j).comp (kernelConjugationHom (p j) b)).ker)).2 ?_ hm
    rintro _ ⟨t,ht,rfl⟩
    apply MonoidHom.mem_ker.mpr
    change r i j (kernelConjugate (p j) b (kernelConjugate (p j) t ⟨z j,hZero j⟩)) = 1
    rw [kernelConjugate_comp]
    refine hKill i j hij (b*t) ((H j).mul_mem hb ht.2) (fun h => hbNot ?_)
    simpa using (H i).mul_mem h ((H i).inv_mem ht.1)

private def cosetLabel [Finite G] (H : Fin d → Subgroup G) (i : Fin d) (g : G ⧸ H i) : ℕ :=
  letI : Finite (G ⧸ H i) := Finite.of_surjective _ QuotientGroup.mk_surjective
  letI := Fintype.ofFinite (G ⧸ H i)
  (Fintype.equivFin (G ⧸ H i) g).val

private theorem cosetLabel_injective [Finite G] (H : Fin d → Subgroup G) (i : Fin d) :
    Function.Injective (cosetLabel H i) := by
  letI : Finite (G ⧸ H i) := Finite.of_surjective _ QuotientGroup.mk_surjective
  letI := Fintype.ofFinite (G ⧸ H i)
  exact Fin.val_injective.comp (Fintype.equivFin (G ⧸ H i)).injective

def cosetConcept [Finite G] (H : Fin d → Subgroup G) (g : G) (i : Fin d) : ℕ :=
  cosetLabel H i (g : G ⧸ H i)

/-- Distinct labels for each coset give a pseudocube with
Natarajan dimension one, on any common label alphabet. -/
theorem cube_natarajan_one_of_coset_labels [Finite G] {Y : Type*}
    (hd : 0 < d) (H : Fin d → Subgroup G) (hFree : CosetRectangleFree H)
    (hNeighbors : ∀ i : Fin d, ∃ z : G, z ∉ H i ∧ ∀ j : Fin d, j ≠ i → z ∈ H j)
    (code : ∀ i, (G ⧸ H i) ↪ Y) :
    ∃ C : Finset (Fin d → Y), DS.Cube 1 C ∧ HasNatarajanDim (↑C : Set (Fin d → Y)) 1 := by
  letI : Fintype G := Fintype.ofFinite G
  let f (g : G) (i : Fin d) := code i (g : G ⧸ H i)
  let F := Set.range f
  let W := Finset.univ.image f
  have hEq (i : Fin d) (g h : G) : f g i = f h i ↔ (g : G ⧸ H i) = h :=
    (code i).injective.eq_iff
  have hstep (i : Fin d) (g z : G) :
      f g i = f (g*z) i ↔ z ∈ H i := by
    rw [hEq,QuotientGroup.eq]
    simp
  have hmem (g : G) : f g ∈ W := Finset.mem_image_of_mem f (Finset.mem_univ _)
  have hW : DS.Cube 1 W := by
    refine ⟨⟨f 1,hmem _⟩,?_⟩
    intro row hrow i
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hrow
    obtain ⟨z,hz,hRest⟩ := hNeighbors i
    let neighbors (b : Fin 2) := if b = 0 then f g else f (g*z)
    refine ⟨neighbors,?_,?_⟩
    · intro a b h
      have hn : f g i ≠ f (g*z) i := fun he => hz ((hstep i g z).mp he)
      have he := congrFun h i
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hn (by simpa [neighbors] using he)).elim
      · exact (hn (by simpa [neighbors] using he.symm)).elim
      · rfl
    · intro b
      fin_cases b
      · exact ⟨hmem _,fun _ _ => rfl⟩
      · refine ⟨hmem _,fun j hj => ?_⟩
        exact ((hstep j g z).mpr (hRest j hj)).symm
  have hNinf : ∃ i : Fin 1 → Fin d, NatarajanShatters F i := by
    let i : Fin d := ⟨0,hd⟩
    obtain ⟨z,hz,_⟩ := hNeighbors i
    refine ⟨fun _ => i,fun _ b => f (if b = true then z else 1) i,?_ ,?_⟩
    · intro a
      change f 1 i ≠ f z i
      intro he
      exact hz ((hstep i 1 z).mp (by simpa only [one_mul] using he))
    · intro b
      exact ⟨f (if b 0 = true then z else 1),⟨_,rfl⟩,fun j => by
        rw [Subsingleton.elim j 0]⟩
  have hNsup (m : ℕ) (x : Fin m → Fin d) (hx : NatarajanShatters F x) : m ≤ 1 := by
    by_contra! hm
    let i : Fin m := ⟨0,by omega⟩
    let j : Fin m := ⟨1,by omega⟩
    have hne : i ≠ j := by intro he; have := congrArg Fin.val he; contradiction
    have hxij := hx.injective.ne hne
    obtain ⟨y,hy,hall⟩ := hx
    have region (a b : Bool) : ∃ g : G, f g (x i) = y i a ∧ f g (x j) = y j b := by
      obtain ⟨p,⟨g,rfl⟩,hp⟩ := hall (fun k => if k = i then a else b)
      exact ⟨g,by simpa using hp i,by simpa [Ne.symm hne] using hp j⟩
    obtain ⟨g,hgi,hgj⟩ := region false false
    obtain ⟨h,hhi,hhj⟩ := region true true
    obtain ⟨a,hai,haj⟩ := region false true
    obtain ⟨b,hbi,hbj⟩ := region true false
    rcases hFree (x i) (x j) hxij g h a b
      ((hEq _ _ _).mp (hgi.trans hai.symm))
      ((hEq _ _ _).mp (hgj.trans hbj.symm))
      ((hEq _ _ _).mp (hhi.trans hbi.symm))
      ((hEq _ _ _).mp (hhj.trans haj.symm)) with hh | hh
    · exact hy i (hgi.symm.trans (((hEq _ _ _).mpr hh).trans hhi))
    · exact hy j (hgj.symm.trans (((hEq _ _ _).mpr hh).trans hhj))
  have hFW : F = ↑W := by ext g; simp [F,W]
  exact ⟨W,hW,hFW ▸ ⟨hNinf,hNsup⟩⟩

/-- The finite coset class on canonical natural labels is a full
ordinary DS witness with Natarajan dimension one. -/
theorem exists_exactDS_natarajan_one_of_finiteCosets [Finite G] (hd : 0 < d)
    (H : Fin d → Subgroup G) (hFree : CosetRectangleFree H)
    (hNeighbors : ∀ i : Fin d, ∃ z : G, z ∉ H i ∧ ∀ j : Fin d, j ≠ i → z ∈ H j) :
    ∃ F : Set (Fin d → ℕ), F.Finite ∧ DS.Exact F 1 d ∧ HasNatarajanDim F 1 := by
  obtain ⟨C,hCube,hN⟩ := cube_natarajan_one_of_coset_labels hd H hFree hNeighbors
    (fun i => ⟨cosetLabel H i,cosetLabel_injective H i⟩)
  let F : Set (Fin d → ℕ) := ↑C
  have hDS : DS.HasDim F 1 d :=
    ⟨Function.Embedding.refl _, C, hCube, fun w hw => ⟨w,hw,fun _ => rfl⟩⟩
  exact ⟨F,C.finite_toSet,⟨hDS,fun m hm => by simpa using DS.atMost_card_domain F 1 m hm⟩,hN⟩

/-- The same coset construction gives a finite alphabet in the form used
by the sharp agnostic amplification theorem. -/
theorem exists_finiteNatOneCube_of_finiteCosets [Finite G] (hd : 0 < d)
    (H : Fin d → Subgroup G) (hFree : CosetRectangleFree H)
    (hNeighbors : ∀ i : Fin d, ∃ z : G, z ∉ H i ∧ ∀ j : Fin d, j ≠ i → z ∈ H j) :
    ∃ (t : ℕ) (C : Finset (Fin d → Fin t)), DS.Cube 1 C ∧
      Risk.natarajanAtMost (↑C : Set (Fin d → Fin t)) 1 := by
  letI := Fintype.ofFinite G
  let code (i : Fin d) : (G ⧸ H i) ↪ Fin (Fintype.card G) := by
    letI : Finite (G ⧸ H i) := Finite.of_surjective _ QuotientGroup.mk_surjective
    letI := Fintype.ofFinite (G ⧸ H i)
    have hcard : Fintype.card (G ⧸ H i) ≤ Fintype.card G :=
      Fintype.card_le_of_surjective _ QuotientGroup.mk_surjective
    exact (Fintype.equivFin (G ⧸ H i)).toEmbedding.trans (Fin.castLEEmb hcard)
  obtain ⟨C,hCube,hN⟩ := cube_natarajan_one_of_coset_labels hd H hFree hNeighbors code
  exact ⟨Fintype.card G,C,hCube,fun _ _ h => hN.2 _ _ h⟩

universe u

/-- Finite coset data satisfying the two conditions of the
Januszkiewicz–Świątkowski construction. -/
structure FiniteCosetGeometry (d : ℕ) where
  Carrier : Type u
  [group : Group Carrier]
  [finite : Finite Carrier]
  sides : Fin d → Subgroup Carrier
  rectangleFree : CosetRectangleFree sides
  replacement : ∀ i : Fin d, ∃ z : Carrier, z ∉ sides i ∧ ∀ j : Fin d, j ≠ i → z ∈ sides j

/-- A family of finite coset geometries supplies the finite pseudocubes of
Natarajan dimension one required for sharp agnostic amplification. -/
theorem finiteNatOneCubes_of_finiteCosetGeometries
    (h : ∀ d : ℕ, 0 < d → Nonempty (FiniteCosetGeometry.{u} d)) :
    ∀ d : ℕ, 0 < d → ∃ (t : ℕ) (C : Finset (Fin d → Fin t)), DS.Cube 1 C ∧
      Risk.natarajanAtMost (↑C : Set (Fin d → Fin t)) 1 := by
  intro d hd
  obtain ⟨data⟩ := h d hd
  letI := data.group
  letI := data.finite
  exact exists_finiteNatOneCube_of_finiteCosets hd data.sides data.rectangleFree data.replacement

end
end LeanPapers.DirectSums


