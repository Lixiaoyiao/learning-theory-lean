import A4CHAtomicFibreTableCoverage

/-! Select one actual atomic learner table from the verified local
test-fibre rules, rather than assuming a table satisfying the result. -/

open Lattice A4Borel A4CodedNull A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem atomicFibreObservation_move {Γ : B} (d : ModelRiskCutNames B) (t : bSet B)
    {s u a b : bSet B} (hs : Γ ≤ s =ᴮ u) (ha : Γ ≤ a =ᴮ b)
    (h : Γ ≤ atomicFibreObservation d t s a) : Γ ≤ atomicFibreObservation d t u b := by
  apply le_iInf
  intro x
  rw [← deduction]
  apply bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl
    (bSet.pair_congr (inf_le_left.trans hs) bSet.bv_refl)) (inf_le_left.trans ha)) bSet.bv_refl
  exact (le_inf (inf_le_left.trans (h.trans (iInf_le _ x))) inf_le_right).trans bv_imp_elim

private theorem fibreSuccess_move {Γ : B} (d : ModelRiskCutNames B) (t : bSet B)
    {s u f g : bSet B} (hs : Γ ≤ s =ᴮ u) (hf : Γ ≤ f =ᴮ g) :
    Γ ≤ namedFibreRuleSuccess d t s f =ᴮ namedFibreRuleSuccess d t u g := by
  have step (s u f g : bSet B) (hs : Γ ≤ s =ᴮ u) (hf : Γ ≤ f =ᴮ g) :
      Γ ≤ namedFibreRuleSuccess d t s f ⊆ᴮ namedFibreRuleSuccess d t u g := by
    apply namedEvent_subset_of_mem
    intro x
    rw [namedFibreRuleSuccess_mem,namedFibreRuleSuccess_mem]
    apply le_inf (inf_le_right.trans inf_le_left)
    rw [← inf_assoc,inf_iSup_eq']
    apply iSup_le
    intro y
    apply le_iSup_of_le y
    have hΓ : (Γ ⊓ (x ∈ᴮ d.testing)) ⊓ ((y ∈ᴮ d.labelCarrier) ⊓
          (atomicFibreLabel d t s x y ⊓ (bSet.pair x y ∈ᴮ f))) ≤ Γ := inf_le_left.trans inf_le_left
    exact le_inf (inf_le_right.trans inf_le_left)
      (le_inf (bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl
        (bSet.pair_congr (hΓ.trans hs) bSet.bv_refl)) bSet.bv_refl) bSet.bv_refl
        (inf_le_right.trans (inf_le_right.trans inf_le_left)))
        (bSet.mem_congr bSet.bv_refl (hΓ.trans hf) (inf_le_right.trans (inf_le_right.trans inf_le_right))))
  exact bSet.subset_ext (step s u f g hs hf) (step u s g f (bSet.bv_symm hs) (bSet.bv_symm hf))

private theorem relativeSection_move {Γ : B} (X H : bSet B) {s u : bSet B} (h : Γ ≤ s =ᴮ u) :
    Γ ≤ namedRelationSection X H s =ᴮ namedRelationSection X H u := by
  have step (s u : bSet B) (h : Γ ≤ s =ᴮ u) :
      Γ ≤ namedRelationSection X H s ⊆ᴮ namedRelationSection X H u := by
    apply namedEvent_subset_of_mem
    intro x
    rw [namedRelationSection_mem,namedRelationSection_mem]
    exact le_inf (inf_le_right.trans inf_le_left) (bSet.mem_congr
      (bSet.pair_congr (inf_le_left.trans h) bSet.bv_refl) bSet.bv_refl (inf_le_right.trans inf_le_right))
  exact bSet.subset_ext (step s u h) (step u s (bSet.bv_symm h))

private theorem relativeComplement_left_move {Γ : B} {P Q : bSet B} (F : bSet B)
    (h : Γ ≤ P =ᴮ Q) : Γ ≤ namedRelativeComplement P F =ᴮ namedRelativeComplement Q F := by
  have step (P Q : bSet B) (h : Γ ≤ P =ᴮ Q) :
      Γ ≤ namedRelativeComplement P F ⊆ᴮ namedRelativeComplement Q F := by
    apply namedEvent_subset_of_mem
    intro x
    rw [namedRelativeComplement_mem,namedRelativeComplement_mem]
    exact le_inf (bSet.mem_congr bSet.bv_refl (inf_le_left.trans h) (inf_le_right.trans inf_le_left))
      (inf_le_right.trans inf_le_right)
  exact bSet.subset_ext (step P Q h) (step Q P (bSet.bv_symm h))

def namedAtomicRowGuarantee (d : ModelRiskCutNames B) (t H : (omegaOne : bSet B).type → bSet B) (N s a f : bSet B) : B :=
  ⨅ i : (omegaOne : bSet B).type, atomicFibreObservation d (t i) s a ⟹
    ((namedFibreRuleSuccess d (t i) s f ∈ᴮ d.testComplete) ⊓
      (namedRelativeComplement (namedRelationSection d.testing (H i) s) (namedFibreRuleSuccess d (t i) s f) ∈ᴮ N))

private theorem namedAtomicRowGuarantee_move {Γ : B} (d : ModelRiskCutNames B)
    (t H : (omegaOne : bSet B).type → bSet B) (N : bSet B) {s u a b f g : bSet B}
    (hs : Γ ≤ s =ᴮ u) (ha : Γ ≤ a =ᴮ b) (hf : Γ ≤ f =ᴮ g)
    (h : Γ ≤ namedAtomicRowGuarantee d t H N s a f) :
    Γ ≤ namedAtomicRowGuarantee d t H N u b g := by
  apply le_iInf
  intro i
  rw [← deduction]
  let D := Γ ⊓ atomicFibreObservation d (t i) u b
  have ho : D ≤ atomicFibreObservation d (t i) s a :=
    atomicFibreObservation_move d (t i) (bSet.bv_symm (inf_le_left.trans hs))
      (bSet.bv_symm (inf_le_left.trans ha)) inf_le_right
  have hOld := (le_inf (inf_le_left.trans (h.trans (iInf_le _ i))) ho).trans bv_imp_elim
  have hS := fibreSuccess_move d (t i) (inf_le_left.trans hs : D ≤ _) (inf_le_left.trans hf)
  have hF := relativeSection_move d.testing (H i) (inf_le_left.trans hs : D ≤ _)
  have he := bSet.bv_trans (namedRelativeComplement_right_congr _ hS) (relativeComplement_left_move _ hF)
  exact le_inf (bSet.mem_congr hS bSet.bv_refl (hOld.trans inf_le_left))
    (bSet.mem_congr he bSet.bv_refl (hOld.trans inf_le_right))

private def atomicTablePremise (d : ModelRiskCutNames B) (t H : (omegaOne : bSet B).type → bSet B)
    (N k f : bSet B) : B :=
  ⨆ s : bSet B, ⨆ a : bSet B, (k =ᴮ bSet.pair s a) ⊓ namedAtomicRowGuarantee d t H N s a f

/-- The atomic component itself is chosen. Its literal successful
sections and high-score misses are certified for every atomic record. -/
theorem exists_namedAtomicFibreTable_coverage {Γ : B} (d : ModelRiskCutNames B)
    (t H : (omegaOne : bSet B).type → bSet B) (At N : bSet B)
    (hObs : Γ ≤ bSet.is_func d.obsGraph) (hNulls : Γ ≤ N ⊆ᴮ d.testComplete)
    (hConst : ∀ i s, Γ ⊓ (s ∈ᴮ d.training) ≤
      ⨆ a : bSet B, (a ∈ᴮ d.obsCarrier) ⊓ atomicFibreObservation d (t i) s a)
    (hRow : ∀ s a, (Γ ⊓ (s ∈ᴮ At)) ⊓ (a ∈ᴮ d.obsCarrier) ≤
      ⨆ f : bSet B, (f ∈ᴮ bSet.functions d.testing d.labelCarrier) ⊓ namedAtomicRowGuarantee d t H N s a f) :
    ∃ G : bSet B, (Γ ≤ bSet.is_func G) ∧
      (Γ ≤ ⨅ q : bSet B, ((q ∈ᴮ modelDecisionDomain d) ⊓ atomicDecisionCase At q) ⟹
        ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓ (bSet.pair q y ∈ᴮ G)) ∧
      ∀ i s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ At) ≤
        ((namedModelSuccessSection d G (t i) s ∈ᴮ d.testComplete) ⊓
          ⨆ F : bSet B, (F ∈ᴮ N) ⊓ ((F ∈ᴮ d.testComplete) ⊓
            (namedRelativeComplement (namedRelationSection d.testing (H i) s)
              (namedModelSuccessSection d G (t i) s) ⊆ᴮ F))) := by
  let P := atomicTablePremise d t H N
  have hPX (f : bSet B) : bSet.B_ext (fun k => P k f) :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const))
  have hPY (k : bSet B) : bSet.B_ext (P k) := by
    refine bSet.B_ext_iSup (h := fun s => bSet.B_ext_iSup (h := fun a => bSet.B_ext_inf bSet.B_ext_const ?_))
    intro f g
    exact namedAtomicRowGuarantee_move d t H N bSet.bv_refl bSet.bv_refl inf_le_left inf_le_right
  have hEach : Γ ≤ ⨅ k : bSet B, (k ∈ᴮ bSet.prod At d.obsCarrier) ⟹
      ⨆ f : bSet B, (f ∈ᴮ bSet.functions d.testing d.labelCarrier) ⊓ P k f := by
    apply le_iInf
    intro k
    rw [← deduction]
    let D := Γ ⊓ (k ∈ᴮ bSet.prod At d.obsCarrier)
    obtain ⟨s,hs,a,ha,hk⟩ := bSet.mem_prod_iff₂.mp (show D ≤ k ∈ᴮ bSet.prod At d.obsCarrier from inf_le_right)
    have hF := (le_inf (le_inf (inf_le_left : D ≤ Γ) hs) ha).trans (hRow s a)
    refine (le_inf le_rfl hF).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro f
    exact le_iSup_of_le f (le_inf (inf_le_right.trans inf_le_left) (le_iSup_of_le s (le_iSup_of_le a
      (le_inf (inf_le_left.trans hk) (inf_le_right.trans inf_le_right)))))
  obtain ⟨T,hT,hSpec,hFn,hTotal⟩ := exists_namedAtomicFiberComponent P hPX hPY hEach
  refine ⟨_,hFn,hTotal,namedAtomicFibreTable_literal_coverage d t H At T N hT hObs hNulls hConst ?_⟩
  intro s a f i
  let D := (Γ ⊓ (bSet.pair (bSet.pair s a) f ∈ᴮ T)) ⊓ atomicFibreObservation d (t i) s a
  have hi : D ≤ P (bSet.pair s a) f := (le_inf
    (inf_le_left.trans (inf_le_left.trans ((hSpec.trans (iInf_le _ _)).trans (iInf_le _ f))))
    (inf_le_left.trans inf_le_right)).trans bv_imp_elim
  refine (le_inf le_rfl hi).trans ?_
  unfold P atomicTablePremise
  simp only [inf_iSup_eq']
  apply iSup_le
  intro u
  apply iSup_le
  intro b
  let K := D ⊓ (((bSet.pair s a) =ᴮ bSet.pair u b) ⊓ namedAtomicRowGuarantee d t H N u b f)
  have hk := bSet.pair_eq_pair_iff.mp (show K ≤ bSet.pair s a =ᴮ bSet.pair u b from inf_le_right.trans inf_le_left)
  have h := namedAtomicRowGuarantee_move d t H N (bSet.bv_symm hk.1) (bSet.bv_symm hk.2)
    bSet.bv_refl (inf_le_right.trans inf_le_right)
  exact (le_inf (h.trans (iInf_le _ i)) (inf_le_left.trans inf_le_right)).trans bv_imp_elim

#print axioms exists_namedAtomicFibreTable_coverage

end A4CH
