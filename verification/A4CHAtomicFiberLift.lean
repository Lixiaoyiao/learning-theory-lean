import A4CHFiberChoice

/-! Evaluation of a table of atomic fiber rules at the actual decision
key. The table is evaluated before the test point is supplied. -/

open Lattice A4Borel A4SectionRisk
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def fiberLookupValue (table q y : bSet B) : B :=
  ⨆ s : bSet B, ⨆ x : bSet B, ⨆ a : bSet B, ⨆ f : bSet B,
    ((q =ᴮ bSet.pair (bSet.pair s x) a) ⊓ (bSet.pair (bSet.pair s a) f ∈ᴮ table)) ⊓
      (bSet.pair x y ∈ᴮ f)

def namedAtomicFiberLift (D Y table : bSet B) : bSet B :=
  namedPairRelation D Y (fiberLookupValue table)

theorem namedAtomicFiberLift_pair (D Y table q y : bSet B) :
    (bSet.pair q y ∈ᴮ namedAtomicFiberLift D Y table) = ((q ∈ᴮ D) ⊓ (y ∈ᴮ Y)) ⊓ fiberLookupValue table q y := by
  unfold namedAtomicFiberLift
  apply namedPairRelation_mem
  · intro z
    unfold fiberLookupValue
    exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
      bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)
        bSet.B_ext_const))))
  · intro p
    unfold fiberLookupValue
    exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
      bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right))))

/-- A fixed table lookup determines the entire test behavior on the
same atomic training/observation row. -/
theorem namedAtomicFiberLift_lookup {Γ : B} {D Y T q s x a y f : bSet B}
    (hT : Γ ≤ bSet.is_func T) (hKey : Γ ≤ q =ᴮ bSet.pair (bSet.pair s x) a)
    (hq : Γ ≤ q ∈ᴮ D) (hy : Γ ≤ y ∈ᴮ Y)
    (hF : Γ ≤ bSet.pair (bSet.pair s a) f ∈ᴮ T) :
    Γ ⊓ (bSet.pair q y ∈ᴮ namedAtomicFiberLift D Y T) = Γ ⊓ (bSet.pair x y ∈ᴮ f) := by
  rw [namedAtomicFiberLift_pair,← inf_assoc,inf_eq_left.mpr (le_inf hq hy)]
  apply le_antisymm
  · apply le_inf inf_le_left
    unfold fiberLookupValue
    simp only [inf_iSup_eq']
    apply iSup_le
    intro u
    apply iSup_le
    intro v
    apply iSup_le
    intro b
    apply iSup_le
    intro g
    let Δ := Γ ⊓ (((q =ᴮ bSet.pair (bSet.pair u v) b) ⊓ (bSet.pair (bSet.pair u b) g ∈ᴮ T)) ⊓
      (bSet.pair v y ∈ᴮ g))
    have hΓ : Δ ≤ Γ := inf_le_left
    have hk : Δ ≤ bSet.pair (bSet.pair s x) a =ᴮ bSet.pair (bSet.pair u v) b :=
      bSet.bv_trans (bSet.bv_symm (hΓ.trans hKey)) (inf_le_right.trans (inf_le_left.trans inf_le_left))
    have h₁ := bSet.pair_eq_pair_iff.mp hk
    have h₂ := bSet.pair_eq_pair_iff.mp h₁.1
    have he : Δ ≤ f =ᴮ g := bSet.eq_of_is_func_of_eq (hΓ.trans hT) (bSet.pair_congr h₂.1 h₁.2)
      (hΓ.trans hF) (inf_le_right.trans (inf_le_left.trans inf_le_right))
    exact bSet.mem_congr (bSet.pair_congr (bSet.bv_symm h₂.2) bSet.bv_refl) (bSet.bv_symm he)
      (inf_le_right.trans inf_le_right)
  · apply le_inf inf_le_left
    exact le_iSup_of_le s (le_iSup_of_le x (le_iSup_of_le a (le_iSup_of_le f
      (le_inf (le_inf (inf_le_left.trans hKey) (inf_le_left.trans hF)) inf_le_right))))

private theorem fileFiberLookup {Γ : B} {At X A Y T s a : bSet B}
    (hT : Γ ≤ bSet.is_func' (bSet.prod At A) (bSet.functions X Y) T)
    (hs : Γ ≤ s ∈ᴮ At) (ha : Γ ≤ a ∈ᴮ A) :
    ∃ f : bSet B, Γ ≤ bSet.is_function X Y f ∧ Γ ≤ bSet.pair (bSet.pair s a) f ∈ᴮ T := by
  have hEx : Γ ≤ ⨆ f : bSet B, (f ∈ᴮ bSet.functions X Y) ⊓ (bSet.pair (bSet.pair s a) f ∈ᴮ T) :=
    (le_inf ((hT.trans inf_le_right).trans (iInf_le _ (bSet.pair s a))) (bSet.prod_mem hs ha)).trans bv_imp_elim
  obtain ⟨f,hf⟩ := bSet.exists_convert hEx (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  exact ⟨f,bSet.mem_functions_iff.mp (hf.trans inf_le_left),hf.trans inf_le_right⟩

private theorem fiberLift_key_is_atomic {Γ : B} {D Y At X A T q y s x a : bSet B}
    (hT : Γ ≤ bSet.is_function (bSet.prod At A) (bSet.functions X Y) T)
    (hKey : Γ ≤ q =ᴮ bSet.pair (bSet.pair s x) a)
    (hPred : Γ ≤ bSet.pair q y ∈ᴮ namedAtomicFiberLift D Y T) :
    Γ ≤ s ∈ᴮ At := by
  rw [namedAtomicFiberLift_pair] at hPred
  refine (le_inf le_rfl (hPred.trans inf_le_right)).trans ?_
  unfold fiberLookupValue
  simp only [inf_iSup_eq']
  apply iSup_le
  intro u
  apply iSup_le
  intro v
  apply iSup_le
  intro b
  apply iSup_le
  intro f
  let Δ := Γ ⊓ (((q =ᴮ bSet.pair (bSet.pair u v) b) ⊓ (bSet.pair (bSet.pair u b) f ∈ᴮ T)) ⊓
    (bSet.pair v y ∈ᴮ f))
  have ht : Δ ≤ bSet.pair (bSet.pair u b) f ∈ᴮ bSet.prod (bSet.prod At A) (bSet.functions X Y) :=
    bSet.mem_of_mem_subset (inf_le_left.trans (hT.trans inf_le_right))
      (inf_le_right.trans (inf_le_left.trans inf_le_right))
  have hu : Δ ≤ u ∈ᴮ At := (bSet.mem_prod_iff.mp ((bSet.mem_prod_iff.mp ht).1)).1
  have he : Δ ≤ s =ᴮ u :=
    (bSet.bv_trans (bSet.bv_symm (inf_le_left.trans hKey)) (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans
      (bSet.eq_of_eq_pair_left.trans bSet.eq_of_eq_pair_left)
  exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl hu

/-- A functional table of atom-fiber rules yields one actual atomic rule
on the decision keys. It is total precisely where the mixed rule uses it. -/
theorem namedAtomicFiberLift_rule {Γ : B} (d : ModelRiskCutNames B) (At T : bSet B)
    (hT : Γ ≤ bSet.is_function (bSet.prod At d.obsCarrier) (bSet.functions d.testing d.labelCarrier) T) :
    let G := namedAtomicFiberLift (modelDecisionDomain d) d.labelCarrier T
    (Γ ≤ bSet.is_func G) ∧
    Γ ≤ ⨅ q : bSet B, ((q ∈ᴮ modelDecisionDomain d) ⊓ atomicDecisionCase At q) ⟹
      ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓ (bSet.pair q y ∈ᴮ G) := by
  let D := modelDecisionDomain d
  let Y := d.labelCarrier
  let G := namedAtomicFiberLift D Y T
  constructor
  · apply le_iInf
    intro q
    apply le_iInf
    intro r
    apply le_iInf
    intro y
    apply le_iInf
    intro z
    rw [← deduction,← deduction]
    let Δ := (Γ ⊓ ((bSet.pair q y ∈ᴮ G) ⊓ (bSet.pair r z ∈ᴮ G))) ⊓ (q =ᴮ r)
    have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
    have hT' : Δ ≤ bSet.is_function (bSet.prod At d.obsCarrier) (bSet.functions d.testing Y) T := hΓ.trans hT
    have hy : Δ ≤ bSet.pair q y ∈ᴮ G := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have hz : Δ ≤ bSet.pair q z ∈ᴮ G := (le_inf (bSet.bv_symm inf_le_right)
      (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans (bSet.B_ext_pair_mem_left r q)
    have hq : Δ ≤ q ∈ᴮ D := (hy.trans_eq (namedAtomicFiberLift_pair D Y T q y)).trans (inf_le_left.trans inf_le_left)
    obtain ⟨p,hp,a,haa,hKey⟩ := bSet.mem_prod_iff₂.mp hq
    obtain ⟨s,_,x,_,hPair⟩ := bSet.mem_prod_iff₂.mp hp
    have hk : Δ ≤ q =ᴮ bSet.pair (bSet.pair s x) a := bSet.bv_trans hKey (bSet.pair_congr hPair bSet.bv_refl)
    have hAt := fiberLift_key_is_atomic hT' hk hy
    obtain ⟨f,hFun,hF⟩ := fileFiberLookup (hT'.trans inf_le_left) hAt haa
    have hY : Δ ≤ y ∈ᴮ Y := (hy.trans_eq (namedAtomicFiberLift_pair D Y T q y)).trans (inf_le_left.trans inf_le_right)
    have hZ : Δ ≤ z ∈ᴮ Y := (hz.trans_eq (namedAtomicFiberLift_pair D Y T q z)).trans (inf_le_left.trans inf_le_right)
    exact bSet.eq_of_is_func_of_eq (hFun.trans (inf_le_left.trans inf_le_left)) bSet.bv_refl
      (((le_inf le_rfl hy).trans_eq (namedAtomicFiberLift_lookup (hT'.trans (inf_le_left.trans inf_le_left)) hk hq hY hF)).trans inf_le_right)
      (((le_inf le_rfl hz).trans_eq (namedAtomicFiberLift_lookup (hT'.trans (inf_le_left.trans inf_le_left)) hk hq hZ hF)).trans inf_le_right)
  · apply le_iInf
    intro q
    rw [← deduction]
    let Δ := Γ ⊓ ((q ∈ᴮ D) ⊓ atomicDecisionCase At q)
    have hq : Δ ≤ q ∈ᴮ D := inf_le_right.trans inf_le_left
    have hΓ : Δ ≤ Γ := inf_le_left
    have hT' : Δ ≤ bSet.is_function (bSet.prod At d.obsCarrier) (bSet.functions d.testing Y) T := hΓ.trans hT
    obtain ⟨p,hp,a,haa,hKey⟩ := bSet.mem_prod_iff₂.mp hq
    obtain ⟨s,_,x,hxx,hPair⟩ := bSet.mem_prod_iff₂.mp hp
    have hk : Δ ≤ q =ᴮ bSet.pair (bSet.pair s x) a := bSet.bv_trans hKey (bSet.pair_congr hPair bSet.bv_refl)
    have hAt : Δ ≤ s ∈ᴮ At := by
      rw [← atomicDecisionCase_on_key At s x a]
      exact (le_inf hk (inf_le_right.trans inf_le_right)).trans
        (atomicDecisionCase_ext At q (bSet.pair (bSet.pair s x) a))
    obtain ⟨f,hFun,hF⟩ := fileFiberLookup (hT'.trans inf_le_left) hAt haa
    have hOut : Δ ≤ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ (bSet.pair x y ∈ᴮ f) :=
      (le_inf ((hFun.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ x)) hxx).trans bv_imp_elim
    refine (le_inf le_rfl hOut).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    apply le_iSup_of_le y
    have hy : Δ ⊓ ((y ∈ᴮ Y) ⊓ (bSet.pair x y ∈ᴮ f)) ≤ y ∈ᴮ Y := inf_le_right.trans inf_le_left
    refine le_inf hy ?_
    exact ((le_inf le_rfl (inf_le_right.trans inf_le_right)).trans_eq
      (namedAtomicFiberLift_lookup (inf_le_left.trans (hT'.trans (inf_le_left.trans inf_le_left)))
        (inf_le_left.trans hk) (inf_le_left.trans hq) hy (inf_le_left.trans hF)).symm).trans inf_le_right

/-- Choose an actual table of admissible per-fiber rules and lift it to
the single atomic component that enters the mixed graph. -/
theorem exists_namedAtomicFiberComponent {Γ : B} {d : ModelRiskCutNames B} {At : bSet B}
    (P : bSet B → bSet B → B)
    (hPX : ∀ y, bSet.B_ext (fun x => P x y)) (hPY : ∀ x, bSet.B_ext (P x))
    (hEach : Γ ≤ ⨅ k : bSet B, (k ∈ᴮ bSet.prod At d.obsCarrier) ⟹
      ⨆ f : bSet B, (f ∈ᴮ bSet.functions d.testing d.labelCarrier) ⊓ P k f) :
    ∃ T : bSet B, (Γ ≤ bSet.is_function (bSet.prod At d.obsCarrier)
        (bSet.functions d.testing d.labelCarrier) T) ∧
      (Γ ≤ ⨅ k : bSet B, ⨅ f : bSet B, (bSet.pair k f ∈ᴮ T) ⟹ P k f) ∧
      let g := namedAtomicFiberLift (modelDecisionDomain d) d.labelCarrier T
      (Γ ≤ bSet.is_func g) ∧ Γ ≤ ⨅ q : bSet B, ((q ∈ᴮ modelDecisionDomain d) ⊓ atomicDecisionCase At q) ⟹
        ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓ (bSet.pair q y ∈ᴮ g) := by
  obtain ⟨T,hT,hP⟩ := exists_namedFunctionalChoice P hPX hPY hEach
  exact ⟨T,hT,hP,namedAtomicFiberLift_rule d At T hT⟩

#print axioms namedAtomicFiberLift_rule
#print axioms exists_namedAtomicFiberComponent

end A4CH
