import Juntas.PairChannel
import Juntas.ReadProcess
import Juntas.Eventual

/-! A paired or trajectory learner on a large cube induces a learner
on the iid core, using a fixed finite tape. Neither training nor
evaluation receives the target as extra information. -/
noncomputable section
open scoped Classical
namespace Juntas.Pairing
variable {ι κ α Ω X : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype X]
    (e : ι ⊕ κ ≃ α) {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (h : Fintype.card ι*ρ ≤ 1)
    (mode : Mode) (t M : ℕ)

def tapeLength (t M : ℕ) := 1+M*(1+t)

theorem generated_reads :
    Reads (tapeLength t M) (generated e h₀ h₁ h mode t M) := by
  have hp : Reads 1 (initial (ι := ι) κ) := (Reads.sample _).pad _
  have hk (x : State ι κ) : Reads t (fun μ => update κ h₀ h₁ h t μ x) := by
    exact (Reads.reject (fun p : Example (Cube ι) => keepStep ρ x.1.1 p.1)
      (fun z => keepStep_range h₀ h₁ h _ _) (Law.point x.1) t).pad _
  exact (Reads.observations hp (K := update κ h₀ h₁ h t) hk M mode).map _

variable {M : ℕ} (ν : Law Ω) (eval : X → Cube α → Ω → Bool)
    (A : Tape α M → Law X)

def succeeds (f : Cube α → Bool) :=
  ((targetLaw h₀ h₁ mode M f).bind A).prob (fun x => risk (labeled f) ν (eval x) ≤ 1/4)

include h in
theorem convert (hloss : M*(3/4:ℝ)^t ≤ 1/20) :
    ∃ B : Learner (Cube ι) X (tapeLength t M), ∀ f : Cube ι → Bool,
      succeeds h₀ h₁ mode ν eval A (expand e f) - 1/20 ≤
      success ((Law.uniform (Cube κ)).prodLaw ν)
        (fun x y z => eval x (combine e (y,z.1)) z.2) B (labeled f) (1/4) := by
  obtain ⟨K,hK⟩ := generated_reads e h₀ h₁ h mode t M
  refine ⟨fun z => (K z).bind A,fun f => ?_⟩
  have he := ((padded_error e h₀ h₁ h mode t M f).bind A).event
    (fun x => risk (labeled (expand e f)) ν (eval x) ≤ 1/4)
  rw [success,← Law.bind_assoc,hK]
  simp_rw [expanded_risk]
  unfold succeeds
  linarith only [(abs_le.mp he).1,hloss]

def Learns (mode : Mode) (ρ : ℝ) (n r M : ℕ) :=
  ∃ (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (Ω X : Type) (_a : Fintype Ω) (_b : Fintype X)
    (ν : Law Ω) (eval : X → Cube (Fin n) → Ω → Bool)
    (A : Tape (Fin n) M → Law X), ∀ f, IsJunta f r →
      2/3 ≤ succeeds h₀ h₁ mode ν eval A f

theorem core {mode : Mode} {n m r : ℕ}
    (hl : Learns mode ρ n r M) (hm : m ≤ n) (hp : m*ρ ≤ 1)
    (hloss : M*(3/4:ℝ)^t ≤ 1/20) :
    LWE.Learns m r (tapeLength t M) := by
  obtain ⟨h₀,h₁,Ω,X,a,b,ν,eval,A,hA⟩ := hl
  let e : Fin m ⊕ Fin (n-m) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  obtain ⟨B,hB⟩ := convert e h₀ h₁ (by simpa using hp) mode t ν eval A hloss
  refine ⟨Cube (Fin (n-m)) × Ω,X,inferInstance,b,(Law.uniform _).prodLaw ν,
    (fun x y z => eval x (combine e (y,z.1)) z.2),B,?_⟩
  intro f hf
  exact le_trans (sub_le_sub (hA _ (padded_junta e hf)) le_rfl) (hB f)

end Juntas.Pairing
