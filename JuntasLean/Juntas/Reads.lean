import Juntas.Correlated
import Juntas.Regroup
import Juntas.Repeat

/-! Finite sample accounting. The postprocessing kernel is chosen
once before the unknown distribution. Independent calls consume
disjoint parts of one labeled tape. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

def Reads {X Y : Type} [Fintype X] [Fintype Y] (m : ℕ) (P : Law X → Law Y) :=
  ∃ K : (Fin m → X) → Law Y, ∀ μ, (μ.iid m).bind K = P μ

namespace Reads
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {m n : ℕ} {P : Law X → Law Y}

theorem free (X : Type) [Fintype X] (m : ℕ) (ν : Law Y) :
    Reads m (fun _ : Law X => ν) :=
  ⟨fun _ => ν,fun _ => Law.bind_const _ _⟩

theorem sample (X : Type) [Fintype X] : Reads 1 (fun μ : Law X => μ) := by
  refine ⟨fun z => Law.point (z 0),fun μ => ?_⟩
  apply Law.ext_mean
  intro g
  rw [Law.mean_bind]
  simp only [Law.mean_point]
  rw [← Law.mean_map (μ.iid 1) (fun z => z 0) g]
  exact congrArg (fun p => Law.mean p g) (Law.pi_marginal (fun _ : Fin 1 => μ) 0)

theorem bind_fixed (hp : Reads m P) (K : Y → Law Z) :
    Reads m (fun μ => (P μ).bind K) := by
  obtain ⟨k,hk⟩ := hp
  exact ⟨fun z => (k z).bind K,fun _ => by dsimp only; rw [← hk,Law.bind_assoc]⟩

theorem map (hp : Reads m P) (f : Y → Z) :
    Reads m (fun μ => (P μ).map f) := by
  obtain ⟨k,hk⟩ := hp
  exact ⟨fun z => (k z).map f,fun _ => by dsimp only; rw [← hk,Law.map_bind]⟩

theorem bind (hp : Reads m P) {Q : Y → Law X → Law Z} (hq : ∀ y, Reads n (Q y)) :
    Reads (m+n) (fun μ => (P μ).bind fun y => Q y μ) := by
  obtain ⟨k,hk⟩ := hp
  choose g hg using hq
  let K (z : Fin (m+n) → X) :=
    (k (z ∘ Fin.castAdd n)).bind fun y => g y (z ∘ Fin.natAdd m)
  refine ⟨K,fun μ => ?_⟩
  apply Law.ext_mean
  intro f
  dsimp only
  rw [Law.mean_bind,Law.iid_append,Law.mean_map,Law.mean_prodLaw,← hk,Law.mean_bind,Law.mean_bind]
  apply congrArg (Law.mean _)
  funext a
  have split (b : Fin n → X) : K (Fin.append a b) = (k a).bind (fun y => g y b) := by
    have h₁ : Fin.append a b ∘ Fin.castAdd n = a := by funext i; simp
    have h₂ : Fin.append a b ∘ Fin.natAdd m = b := by funext i; simp
    simp only [K,h₁,h₂]
  simp only [split,Law.mean_bind,← hg]
  rw [Law.mean_comm]

theorem mono (hp : Reads m P) (h : m ≤ n) : Reads n P := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  have he := hp.bind (Q := fun y _ => Law.point y) (fun y => free X j _)
  obtain ⟨K,hk⟩ := he
  refine ⟨K,fun μ => ?_⟩
  rw [hk]
  apply Law.ext_mean
  intro f
  simp only [Law.mean_bind,Law.mean_point]

theorem iid (hp : Reads m P) (t : ℕ) : Reads (t*m) (fun μ => (P μ).iid t) := by
  obtain ⟨K,hK⟩ := hp
  refine ⟨fun z => Law.piLaw (fun i : Fin t => K (Law.cut finProdFinEquiv z i)),fun μ => ?_⟩
  have hh : (μ.iid (t*m)).map (Law.cut finProdFinEquiv) =
      (μ.iid m).iid t := Law.iid_cut _ _
  dsimp only
  rw [← hK,Law.iid_bind,← hh,Law.bind_map]

theorem pad (hp : Reads m P) (ν : Law Z) :
    Reads m (fun μ => (P μ).prodLaw ν) := by
  have he := hp.bind_fixed (fun y => ν.map (fun z => (y,z)))
  convert he using 1
  funext μ
  apply Law.ext_mean
  intro g
  simp only [Law.mean_prodLaw,Law.mean_bind,Law.mean_map]

end Reads
end Juntas
