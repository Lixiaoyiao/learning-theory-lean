import Juntas.Condition

/-! Independent batches, postprocessing and abstract distinguishers. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Law

variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]

theorem pi_bind [DecidableEq ι] (μ : ι → Law α) (k : ι → α → Law β) :
    piLaw (fun i => (μ i).bind (k i)) =
    (piLaw μ).bind (fun xs => piLaw fun i => k i (xs i)) := by
  ext ys
  change (∏ i, ∑ x, (μ i).w x * (k i x).w (ys i)) =
    ∑ xs : ι → α, (∏ i, (μ i).w (xs i)) * ∏ i, (k i (xs i)).w (ys i)
  rw [Fintype.prod_sum (fun i x => (μ i).w x * (k i x).w (ys i))]
  simp only [prod_mul_distrib]

theorem iid_bind (μ : Law α) (k : α → Law β) (m : ℕ) :
    (μ.bind k).iid m = (μ.iid m).bind (fun xs => piLaw fun i => k (xs i)) :=
  pi_bind _ _

theorem pi_prod [DecidableEq ι] (μ : ι → Law α) (ν : ι → Law β) :
    piLaw (fun i => (μ i).prodLaw (ν i)) =
      ((piLaw μ).prodLaw (piLaw ν)).map (fun z i => (z.1 i,z.2 i)) := by
  let e : ((ι → α) × (ι → β)) ≃ (ι → α × β) :=
    ⟨fun z i => (z.1 i,z.2 i),fun z => (fun i => (z i).1,fun i => (z i).2),
      fun _ => rfl,fun _ => rfl⟩
  apply ext_mean
  intro f
  rw [mean_map,mean,← e.sum_comp]
  simp [mean,piLaw,prodLaw,prod_mul_distrib,e]

theorem iid_prod (μ : Law α) (ν : Law β) (v : ℕ) :
    (μ.prodLaw ν).iid v =
      ((μ.iid v).prodLaw (ν.iid v)).map (fun z i => (z.1 i,z.2 i)) :=
  pi_prod _ _

theorem mean_prod_comm (μ : Law α) (ν : Law β) (f : α × β → ℝ) :
    (μ.prodLaw ν).mean f = ν.mean fun y => μ.mean fun x => f (x,y) := by
  rw [mean_prodLaw,mean_comm]

theorem prod_bind (μ : Law α) (ν : Law β) (k : α → Law γ)
    {δ : Type} [Fintype δ] (g : β → Law δ) :
    (μ.bind k).prodLaw (ν.bind g) =
    (μ.prodLaw ν).bind fun x => (k x.1).prodLaw (g x.2) := by
  apply ext_mean
  intro f
  simp only [mean_bind,mean_prodLaw]
  apply congrArg μ.mean
  funext x
  rw [mean_comm]

theorem uniform_pi [DecidableEq ι] [Nonempty α] :
    piLaw (fun _ : ι => uniform α) = uniform (ι → α) := by
  ext f
  simp [piLaw,uniform]

theorem iid_append (μ : Law α) (m n : ℕ) :
    (μ.iid (m+n)) = ((μ.iid m).prodLaw (μ.iid n)).map (fun z => Fin.append z.1 z.2) := by
  let e : (Fin m → α) × (Fin n → α) ≃ (Fin (m+n) → α) :=
    ⟨fun z => Fin.append z.1 z.2,fun z => (z ∘ Fin.castAdd n,z ∘ Fin.natAdd m),by
       intro z
       ext <;> simp, by
       intro z
       funext i
       cases i using Fin.addCases <;> simp⟩
  apply ext_mean
  intro f
  rw [mean_map,mean,← e.sum_comp]
  apply sum_congr rfl
  intro z _
  change (∏ i, μ.w (Fin.append z.1 z.2 i)) * f (Fin.append z.1 z.2) =
    ((∏ i, μ.w (z.1 i)) * ∏ i, μ.w (z.2 i)) * _
  rw [Fin.prod_univ_add]
  simp

theorem split_iid (μ : Law α) (m n : ℕ) :
    ((μ.iid (m+n)).map (fun z => (z ∘ Fin.castAdd n,z ∘ Fin.natAdd m))) =
      (μ.iid m).prodLaw (μ.iid n) := by
  apply ext_mean
  intro f
  rw [iid_append,mean_map,mean_map]
  apply congrArg (mean _)
  funext z
  apply congrArg f
  ext <;> simp

end Juntas.Law
