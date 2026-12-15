import Juntas.Containment
import Juntas.TradeLower
import Juntas.Eventual

/-! Interfaces for target classes at fixed input size. The quantifier
over targets is *inside* the choice of one randomized learner.
Evaluation may use additional coins. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.PAC

abbrev Concept (n : ℕ) := (Cube (Fin n) → Bool) → Prop

def junta (n r : ℕ) : Concept n := fun f => IsJunta f r
def disjoint (n r : ℕ) : Concept n := fun f =>
  ∃ F, EqualBlocks F r ∧ threshold F = f
def trees (n L : ℕ) : Concept n := fun f =>
  ∃ T : DecisionTree (Fin n), T.leaves ≤ L ∧ ∀ x, DecisionTree.run x T = f x
def formulas (n L : ℕ) : Concept n := fun f =>
  ∃ T : Finset (Term (Fin n)), T.card ≤ L ∧ dnf T = f

def Passive {n : ℕ} (P : Concept n) (m : ℕ) :=
  ∃ (H Ω : Type) (_hH : Fintype H) (_hΩ : Fintype Ω)
    (ν : Law Ω) (eval : H → Cube (Fin n) → Ω → Bool)
    (A : Learner (Cube (Fin n)) H m),
    ∀ f, P f → 2/3 ≤ success ν eval A (labeled f) (1/4)

def Hybrid {n : ℕ} (P : Concept n) (m q : ℕ) :=
  ∃ (H Ω R : Type) (_hH : Fintype H) (_hΩ : Fintype Ω) (_hR : Fintype R)
    (ν : Law Ω) (eval : H → Cube (Fin n) → Ω → Bool) (coins : Law R)
    (A : (Fin m → Example (Cube (Fin n))) → R → Plan (Fin n) H q),
    ∀ f, P f → 2/3 ≤ hybridSuccess eval ν coins A (labeled f) f

variable {n N r L m q : ℕ} {s : ℝ} {P Q : Concept n}

theorem junta_tree (h : 2^r ≤ L) : junta n r ≤ trees n L := by
  intro f hf
  obtain ⟨T,hT,he⟩ := IsJunta.tree hf
  exact ⟨T,hT.trans h,he⟩

theorem junta_formula (h : 2^r ≤ L) : junta n r ≤ formulas n L := by
  intro f hf
  obtain ⟨T,hT,he⟩ := IsJunta.dnf hf
  exact ⟨T,hT.trans h,he⟩

theorem equal_junta : disjoint n r ≤ junta n r := by
  rintro f ⟨F,hF,rfl⟩
  exact threshold_junta hF.2.2.1

theorem Passive.restrict (h : Passive P m) (hp : Q ≤ P) : Passive Q m := by
  obtain ⟨H,Ω,i,j,ν,eval,A,hA⟩ := h
  exact ⟨H,Ω,i,j,ν,eval,A,fun f hf => hA _ (hp f hf)⟩

theorem Hybrid.restrict (h : Hybrid P m q) (hp : Q ≤ P) : Hybrid Q m q := by
  obtain ⟨H,Ω,R,i,j,k,ν,eval,coins,A,hA⟩ := h
  exact ⟨H,Ω,R,i,j,k,ν,eval,coins,A,fun f hf => hA _ (hp f hf)⟩

theorem Passive.as_junta (h : Passive P m) (hp : junta n r ≤ P) :
    LWE.Learns n r m := by
  obtain ⟨H,Ω,i,j,ν,eval,A,hA⟩ := h
  exact ⟨Ω,H,j,i,ν,eval,A,fun f hf => (by norm_num : (2:ℝ)/3-1/20 ≤ 2/3).trans
    (hA f (hp f hf))⟩

theorem Passive.parity {P : Concept (N^2)} (h : Passive P m)
    (hp : disjoint (N^2) r ≤ P) (hn : Trade.Fits N r s)
    (hm : Trade.AdmissibleSamples N r s m) : Trade.Win N r s (m+400) := by
  obtain ⟨H,Ω,i,j,ν,eval,A,hA⟩ := h
  exact hn.passive ν eval hm A (fun F hF => hA _ (hp _ ⟨F,hF,rfl⟩))

theorem Hybrid.parity {P : Concept (N^2)} (h : Hybrid P m q)
    (hp : disjoint (N^2) r ≤ P) (hn : Trade.Fits N r s)
    (hm : Trade.AdmissibleSamples N r s m) (hq : q ≤ N^2) :
    Trade.Win N r s (m+checkCount q+2000) := by
  obtain ⟨H,Ω,R,i,j,k,ν,eval,coins,A,hA⟩ := h
  exact hn.hybrid ν eval hm hq coins A (fun F hF => hA _ (hp _ ⟨F,hF,rfl⟩))

end Juntas.PAC
