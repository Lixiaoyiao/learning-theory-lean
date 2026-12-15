import Juntas.SyndromeLaw
import Juntas.Arrangement
import Juntas.RowTest

/-! The ideal experiment on a correctly guessed ordered matrix. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K J L O N : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    [Fintype O] [DecidableEq O] [Fintype N] [DecidableEq N]
    {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (c : Codec K)
    (H : J → L → K)

structure Scheme (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (c : Codec K) (H : J → L → K) where
  M : (L → K) → J ⊕ L → Equiv.Perm Word
  linear : ∀ w i, BinaryLinear (M w i)
  π : Law (L → K)
  uniform : π.bind (fun w => (allNoise h₀ h₁ (J ⊕ L)).map
    (sendNoise c (systematic H) M w)) = Law.uniform _
  constant : ∀ w x, 0 < (allNoise h₀ h₁ (J ⊕ L)).w x →
    member c (systematic H) (sendNoise c (systematic H) M w x) =
      member c (systematic H) w

theorem scheme_exists (hs : Separated c (systematic H))
    (hη : 512*η ≤ 1)
    (ht : columnCost (Fintype.card J+Fintype.card L) (Fintype.card K) η < 1/2) :
    Nonempty (Scheme h₀ h₁ c H) := by
  obtain ⟨M,hm,π,_,he,hc⟩ :=
    syndrome_transport h₀ h₁ c _ hs hη (by rwa [Fintype.card_sum])
  exact ⟨⟨M,hm,π,he,hc⟩⟩

abbrev Aux (K J L : Type) := (L → K) × (J ⊕ L → Word)
variable {h₀ h₁ c H} (S : Scheme h₀ h₁ c H) (e : Arrangement J O N)

namespace Scheme

def aux : Law (Aux K J L) := S.π.prodLaw (allNoise h₀ h₁ _)
def perturb (a : Aux K J L) := transform c (S.M a.1) a.2
def residual (a : Aux K J L) := sendNoise c (systematic H) S.M a.1 a.2

def output (a : Aux K J L) (x : J → K) (z : O → K) : Example (Input K N L) :=
  (((ungroup e K).symm (x + (S.perturb a ∘ Sum.inl),z),
    applyRows H x + (S.perturb a ∘ Sum.inr) + a.1),member c (systematic H) a.1)

theorem aux_joint (g : (L → K) → Bool → ℝ) :
    S.aux.mean (fun a => g (S.residual a) (member c (systematic H) a.1)) =
      avg (fun v => g v (member c (systematic H) v)) := by
  let T : Transport (L → K) (J ⊕ L → Word) (allNoise h₀ h₁ _)
      (member c (systematic H)) :=
    ⟨S.π,sendNoise c (systematic H) S.M,S.uniform,S.constant⟩
  rw [aux,Law.mean_prodLaw]
  exact T.joint g

omit [DecidableEq N] [DecidableEq O] [Fintype O] [Fintype N] in
theorem output_residual (a : Aux K J L) (x : J → K) (z : O → K) :
    (S.output e a x z).1.2 =
    applyRows H (x + (S.perturb a ∘ Sum.inl)) + S.residual a := by
  have he (u v : J → K) : applyRows H (u+v) = applyRows H u + applyRows H v := by
    simp [applyRows,add_smul,sum_add_distrib]
  change applyRows H x + (S.perturb a ∘ Sum.inr) + a.1 =
    applyRows H _ + (a.1 + (applyRows H (S.perturb a ∘ Sum.inl) + S.perturb a ∘ Sum.inr))
  rw [he]
  have hh := c.two_vec (applyRows H (S.perturb a ∘ Sum.inl))
  conv_lhs => rw [← add_zero (applyRows H x),← hh]
  abel

theorem input_equiv (g : Example (Input K N L) → ℝ) (a : Aux K J L) :
    (Law.uniform (J → K)).mean (fun x => (Law.uniform (O → K)).mean (fun z =>
      g (S.output e a x z))) =
      avg fun y : N → K => g ((y,applyRows (place e H) y + S.residual a),
        member c (systematic H) a.1) := by
  let d := S.perturb a ∘ Sum.inl
  let R : ((J → K) × (O → K)) ≃ (N → K) :=
    (Equiv.prodCongr (Equiv.addRight d) (Equiv.refl _)).trans (ungroup e K).symm
  simp only [Law.mean_uniform]
  refine Eq.trans (avg_prod (fun z => g (S.output e a z.1 z.2))).symm ?_
  apply avg_equiv R
  rintro ⟨x,z⟩
  have hx : R (x,z) = (ungroup e K).symm (x + d,z) := rfl
  rw [hx,place_action,selected_join]
  exact congrArg g (Prod.ext (Prod.ext (by rfl) (S.output_residual e a x z)) rfl)

theorem ideal_clean :
    idealRows S.aux (S.output e) = labeled (detected c (place e H) (systematic H)) := by
  apply Law.ext_mean
  intro g
  rw [idealRows,Law.mean_bind]
  simp only [Law.mean_bind,Law.mean_map,S.input_equiv e g]
  let f (v : L → K) (b : Bool) := avg (fun y : N → K =>
    g ((y,applyRows (place e H) y + v),b))
  refine Eq.trans (S.aux_joint f) ?_
  rw [labeled,Law.mean_map,Law.mean_uniform,avg_prod]
  unfold f
  rw [avg_comm]
  apply congrArg avg
  funext y
  let h := applyRows (place e H) y
  apply avg_equiv (Equiv.addLeft h)
  intro v
  change g ((y,h+v),member c _ v) = g ((y,h+v),member c _ (h+v+h))
  rw [add_comm h v,add_assoc,c.two_vec,add_zero]

end Scheme
end Juntas.Decoding
