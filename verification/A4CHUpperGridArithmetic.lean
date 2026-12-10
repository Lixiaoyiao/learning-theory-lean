import A4CHMixedRuleRiskUpper

/-! Canonical checked-natural and rounded-cut arithmetic discharges all
arithmetic premises in the actual model upper comparison. -/

open A4SectionRisk A4BooleanReal Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedGraph_functional {I : Type} (a b : I → bSet B) (w : I → B)
    (hc : ∀ i j, (a i =ᴮ a j) ≤ b i =ᴮ b j) :
    (⊤ : B) ≤ bSet.is_func (bSet.mk I (fun i => bSet.pair (a i) (b i)) w) := by
  apply le_iInf
  intro x
  apply le_iInf
  intro y
  apply le_iInf
  intro u
  apply le_iInf
  intro v
  rw [← deduction,← deduction,top_inf_eq,bSet.mem_unfold,bSet.mem_unfold]
  simp only [iSup_inf_eq',inf_iSup_eq']
  apply iSup_le
  intro j
  apply iSup_le
  intro i
  let P := w i ⊓ (bSet.pair x u =ᴮ bSet.pair (a i) (b i))
  let Q := w j ⊓ (bSet.pair y v =ᴮ bSet.pair (a j) (b j))
  let Δ := (P ⊓ Q) ⊓ (x =ᴮ y)
  have hi := bSet.pair_eq_pair_iff.mp
    (show Δ ≤ bSet.pair x u =ᴮ bSet.pair (a i) (b i) from inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hj := bSet.pair_eq_pair_iff.mp
    (show Δ ≤ bSet.pair y v =ᴮ bSet.pair (a j) (b j) from inf_le_left.trans (inf_le_right.trans inf_le_right))
  have h := bSet.bv_trans (bSet.bv_symm hi.1) (bSet.bv_trans (show Δ ≤ x =ᴮ y from inf_le_right) hj.1)
  exact bSet.bv_trans hi.2 (bSet.bv_trans (h.trans (hc i j)) (bSet.bv_symm hj.2))

theorem modelNatSuccGraph_is_func :
    (⊤ : B) ≤ bSet.is_func (bSet.mk ℕ (fun j => bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1))) (fun _ => ⊤)) := by
  apply namedGraph_functional
  intro i j
  by_cases h : i = j
  · subst j
    exact le_top.trans bSet.bv_refl
  · rw [bSet.of_nat_inj' h]
    exact bot_le

def modelNatSuccGraph (B : Type) [NontrivialCompleteBooleanAlgebra B] : bSet B :=
  bSet.mk ℕ (fun j => bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1))) (fun _ => ⊤)

def modelNatLEGraph (B : Type) [NontrivialCompleteBooleanAlgebra B] : bSet B :=
  bSet.mk {p : ℕ × ℕ // p.1 ≤ p.2} (fun p => bSet.pair (bSet.of_nat p.val.1) (bSet.of_nat p.val.2)) (fun _ => ⊤)

theorem modelWeightedAddGraph_is_func : (⊤ : B) ≤ bSet.is_func (modelWeightedAddGraph B) := by
  let R := roundedCutCarrier B
  let I := ℕ × ℕ × R.type × R.type
  let a (i : I) := modelGridWeightKey i.1 i.2.1 (R.func i.2.2.1) (R.func i.2.2.2)
  let b (i : I) := addCut (R.func i.2.2.2) (scaleCut ((i.2.1:ℚ)/(i.1:ℚ)) (R.func i.2.2.1))
  let w (i : I) := R.bval i.2.2.1 ⊓ R.bval i.2.2.2
  change (⊤ : B) ≤ bSet.is_func (bSet.mk I (fun i => bSet.pair (a i) (b i)) w)
  apply namedGraph_functional
  rintro ⟨m,j,p,u⟩ ⟨m',j',p',u'⟩
  let Δ := a (m,j,p,u) =ᴮ a (m',j',p',u')
  have h1 := bSet.pair_eq_pair_iff.mp (show Δ ≤ bSet.pair _ _ =ᴮ bSet.pair _ _ from le_rfl)
  have h2 := bSet.pair_eq_pair_iff.mp h1.2
  have h3 := bSet.pair_eq_pair_iff.mp h2.2
  by_cases hm : m = m'
  · subst m'
    by_cases hj : j = j'
    · subst j'
      exact addCut_congr h3.2 (scaleCut_congr _ h3.1)
    · exact (h2.1.trans_eq (bSet.of_nat_inj' hj)).trans bot_le
  · exact (h1.1.trans_eq (bSet.of_nat_inj' hm)).trans bot_le

theorem NamedUpperGridArithmetic.of_canonical {Γ : B} (d : ModelRiskCutNames B)
    (hReal : d.reals = roundedCutCarrier B) (hFloor : d.floor = modelFloorGraph B)
    (hAdd : d.addWeight = modelWeightedAddGraph B) (hLess : d.gridLess = modelGridLessGraph B)
    (hNatZero : d.natZero = bSet.of_nat 0) (hRealZero : Γ ≤ d.realZero =ᴮ checkedCut 0)
    (hOrd : d.natOrder = modelNatLEGraph B) (hSucc : d.succ = modelNatSuccGraph B) :
    NamedUpperGridArithmetic Γ d := by
  refine ⟨hReal,hFloor,hAdd,?_,hLess,hNatZero,hRealZero,?_,?_,?_⟩
  · rw [hAdd]
    exact le_top.trans modelWeightedAddGraph_is_func
  · rw [hSucc]
    exact le_top.trans modelNatSuccGraph_is_func
  · intro m j hj
    rw [hOrd]
    exact le_top.trans (bSet.mem_mk' (modelNatLEGraph B) ⟨(j,m),hj⟩)
  · intro j
    rw [hSucc]
    exact le_top.trans (bSet.mem_mk' (modelNatSuccGraph B) j)

#print axioms modelWeightedAddGraph_is_func
#print axioms NamedUpperGridArithmetic.of_canonical

end A4CH
