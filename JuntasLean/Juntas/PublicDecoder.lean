import Juntas.Scheme
import Juntas.BinaryRows

/-! The simulated example is a function of the public instance, a
coloring and an ordered guess. No support oracle occurs in publicRows. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding

variable {K N L J O D X : Type} [Field K] [Module F2 K] [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    [Fintype O] [DecidableEq O] [Fintype N] [DecidableEq N]
    [Fintype D] [DecidableEq D] [Fintype X]

theorem iid_ungroup (e : Arrangement J O N) (μ : Law X) :
    (Law.piLaw (fun _ : N => μ)).map (ungroup e X) =
      (Law.piLaw (fun _ : J => μ)).prodLaw (Law.piLaw (fun _ : O => μ)) := by
  apply Law.ext_mean
  intro g
  rw [Law.mean_map]
  conv_rhs => rw [Law.mean,← (ungroup e X).sum_comp]
  rw [Law.mean]
  apply sum_congr rfl
  intro z _
  change (∏ i : N, μ.w (z i)) * _ =
    ((∏ j : J, μ.w (z (e (.inl j)))) * ∏ j : O, μ.w (z (e (.inr j)))) * _
  rw [← e.prod_comp (fun i => μ.w (z i)),Fintype.prod_sum_type]

def errorOrder (e : Arrangement J O N) (L : Type) : Arrangement (J ⊕ L) O (N ⊕ L) where
  toFun z := match z with
    | .inl (.inl j) => .inl (e (.inl j))
    | .inl (.inr i) => .inr i
    | .inr o => .inl (e (.inr o))
  invFun z := match z with
    | .inr i => .inl (.inr i)
    | .inl n => match e.symm n with
      | .inl j => .inl (.inl j)
      | .inr o => .inr o
  left_inv z := by rcases z with (j|i)|o <;> simp
  right_inv z := by
    rcases z with n|i
    · obtain ⟨a,rfl⟩ := e.surjective n
      cases a <;> simp
    rfl

variable {η : ℝ} {h₀ : 0 ≤ η} {h₁ : η ≤ 1} {c : Codec K} {H : J → L → K}
  (S : Scheme h₀ h₁ c H) (χ : N → J) (A : N → D → K) (B : L → D → K)
  (e : Arrangement J O N)

namespace Scheme

def scene (s : Bin D) (w : L → K) (x : N ⊕ L → Word) : Example (Input K N L) :=
  let err j := c.bits.symm (S.M w (.inl (χ j)) (x (.inl j)))
  let reply i := c.bits.symm (S.M w (.inr i) (x (.inr i)))
  ((binMatrix A s + err,binMatrix B s + reply + w), member c (systematic H) w)

def publicRows : Law (Example (Input K N L)) :=
  S.π.bind fun w => (allNoise h₀ h₁ (N ⊕ L)).bind fun x =>
    (Law.uniform (Bin D)).map fun s => S.scene χ A B s w x

def changeRest (a : Aux K J L) : (O → K) ≃ₗ[F2] (O → K) :=
  linearWords c (fun o => S.M a.1 (.inl (χ (e (.inr o)))))
    (fun o => S.linear a.1 (.inl (χ (e (.inr o)))))

omit [DecidableEq O] [DecidableEq N] [DecidableEq D] in
theorem scene_identity (hχ : Aligned e χ) (w : L → K) (x : N ⊕ L → Word) (s : Bin D) :
    let z := ungroup (errorOrder e L) Word x
    let a : Aux K J L := (w,z.1)
    S.scene χ A (syndromeMatrix A (place e H)) s w x =
      S.output e a (binMatrix (selected e A) s)
        (binMatrix (unused e A) s + S.changeRest χ e a (wordIsom c O z.2)) := by
  dsimp only
  refine Prod.ext ?_ rfl
  apply Prod.ext
  · apply (ungroup e K).injective
    simp only [output,Equiv.apply_symm_apply]
    apply Prod.ext
    · funext j
      change binMatrix A s (e (.inl j)) +
        c.bits.symm (S.M w (.inl (χ (e (.inl j)))) (x (.inl (e (.inl j))))) = _
      rw [hχ j]; rfl
    · rw [changeRest,linearWords_apply]
      rfl
  simp only [scene,output]
  rw [bin_selected A e H s]
  rfl

theorem public_eq (hχ : Aligned e χ) :
    S.publicRows χ A (syndromeMatrix A (place e H)) =
      realRows S.aux (S.changeRest χ e) (S.output e) (clippedField c h₀ h₁ O)
        (binMatrix (selected e A)) (binMatrix (unused e A)) := by
  apply Law.ext_mean
  intro g
  simp only [publicRows,realRows,aux,Law.mean_bind,Law.mean_map,Law.mean_prodLaw,
    clippedField]
  apply congrArg S.π.mean
  funext w
  let F (z : (J ⊕ L → Word) × (O → Word)) (s : Bin D) :=
    g (S.output e (w,z.1) (binMatrix (selected e A) s)
      (binMatrix (unused e A) s + S.changeRest χ e (w,z.1) (wordIsom c O z.2)))
  have he : ((allNoise h₀ h₁ (N ⊕ L)).map (ungroup (errorOrder e L) Word)).mean
      (fun z => (Law.uniform (Bin D)).mean (F z)) =
      (allNoise h₀ h₁ (J ⊕ L)).mean (fun x => (Law.uniform (Bin D)).mean
        fun s => (allNoise h₀ h₁ O).mean fun y => F (x,y) s) := by
    unfold allNoise
    rw [iid_ungroup,Law.mean_prodLaw]
    apply congrArg (Law.mean _)
    funext x
    rw [Law.mean_comm]
  rw [Law.mean_map] at he
  refine Eq.trans ?_ he
  apply congrArg (allNoise h₀ h₁ (N ⊕ L)).mean
  funext x
  apply congrArg (Law.uniform (Bin D)).mean
  funext s
  exact congrArg g (S.scene_identity χ A e hχ w x s)

end Scheme
end Juntas.Decoding
