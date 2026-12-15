import Juntas.NineCode
import Juntas.Regroup
import Mathlib.Tactic.FinCases

/-! Repacking independent equations into triples and then into nine.
The grouping is an actual bijection, the same under both experiments. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {W V E G J X : Type} [AddCommGroup W] [AddCommGroup V]
  [Fintype W] [Fintype V] [Fintype E] [Fintype G] [Fintype J] [DecidableEq J] [Fintype X]

def zipCols (W V J : Type) : ((J → W) × (J → V)) ≃ (J → W × V) :=
  ⟨fun z j => (z.1 j,z.2 j),fun p => (fun j => (p j).1,fun j => (p j).2),
    fun _ => rfl,fun _ => rfl⟩

def merge (W V J : Type) : (Rows W J × Rows V J) ≃ Rows (W × V) J :=
  ⟨fun z => (zipCols W V J (z.1.1,z.2.1),(z.1.2,z.2.2)),
    fun x => ((fun j => (x.1 j).1,x.2.1),(fun j => (x.1 j).2,x.2.2)),
    fun _ => rfl,fun _ => rfl⟩

theorem merge_law (μ : Law E) (ν : Law G) (u : E → W) (v : G → V) (S : Finset J) :
    ((noisyRows μ u S).prodLaw (noisyRows ν v S)).map (merge W V J) =
      noisyRows (μ.prodLaw ν) (Prod.map u v) S := by
  apply Law.ext_mean
  intro f
  unfold noisyRows
  rw [Law.prod_bind,Law.mean_map,Law.mean_bind,Law.mean_bind]
  apply congrArg (μ.prodLaw ν).mean
  funext z
  rw [Law.mean_prodLaw,Law.mean_map,Law.mean_map,← Law.map_equiv_uniform (zipCols W V J),
    Law.mean_map,← Law.uniform_prod,Law.mean_prodLaw]
  apply congrArg (Law.uniform (J → W)).mean
  funext A
  rw [Law.mean_map]
  apply congrArg (Law.uniform (J → V)).mean
  funext B
  apply congrArg f
  apply Prod.ext
  · rfl
  apply Prod.ext
  · simp [merge,zipCols,Prod.fst_sum]
  simp [merge,zipCols,Prod.snd_sum]

theorem Law.product_map {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]
    (μ : Law X) (ν : Law Y) (f : X → Z) (g : Y → T) :
    (μ.map f).prodLaw (ν.map g) = (μ.prodLaw ν).map (Prod.map f g) := by
  apply Law.ext_mean
  intro t
  simp only [Law.mean_map,Law.mean_prodLaw]
  rfl

def merge3 (W J : Type) : Tri (Rows W J) ≃ Rows (Tri W) J :=
  (Equiv.prodCongr (Equiv.refl _) (merge W W J)).trans (merge W (W × W) J)

theorem merge3_law (μ : Law E) (u : E → W) (S : Finset J) :
    (tripleLaw (noisyRows μ u S)).map (merge3 W J) =
      noisyRows (tripleLaw μ) (tripleMap u) S := by
  have he : noisyRows (tripleLaw μ) (tripleMap u) S =
      ((noisyRows μ u S).prodLaw (noisyRows (μ.prodLaw μ) (Prod.map u u) S)).map
        (merge W (W × W) J) := (merge_law μ (μ.prodLaw μ) u (Prod.map u u) S).symm
  rw [he,← merge_law μ μ u u S]
  have hh (ν : Law (Rows W J)) : ν.map id = ν := by
    apply Law.ext_mean
    intro f
    rw [Law.mean_map]; rfl
  let ν := noisyRows μ u S
  have h' := Law.product_map ν (ν.prodLaw ν) id (merge W W J)
  rw [hh] at h'
  rw [h',Law.map_comp]
  rfl

def three (X : Type) : (Fin 3 → X) ≃ Tri X :=
  ⟨fun z => (z 0,z 1,z 2),fun p => Fin.cons p.1
    (Fin.cons p.2.1 (Fin.cons p.2.2 (fun i => Fin.elim0 i))),
    fun _ => by funext i; fin_cases i <;> rfl, fun _ => rfl⟩

theorem three_iid (μ : Law X) : (μ.iid 3).map (three X) = tripleLaw μ := by
  apply Law.ext_mean
  intro g
  rw [Law.mean_map]
  conv_rhs => rw [Law.mean,← (three X).sum_comp]
  rw [Law.mean]
  apply sum_congr rfl
  intro z _
  simp [Law.iid,Law.piLaw,tripleLaw,Law.prodLaw,Fin.prod_univ_succ,three]

def packThree (W J : Type) := (three (Rows W J)).trans (merge3 W J)
def packNine (W J : Type) :
    (Fin 3 → Fin 3 → Rows W J) ≃ Rows (Nine W) J :=
  (Equiv.piCongrRight fun _ => packThree W J).trans (packThree (Tri W) J)

theorem pack_three_law (μ : Law E) (u : E → W) (S : Finset J) :
    ((noisyRows μ u S).iid 3).map (packThree W J) =
      noisyRows (tripleLaw μ) (tripleMap u) S := by
  rw [← merge3_law,← three_iid,Law.map_comp]; rfl

theorem pack_nine_law (μ : Law E) (u : E → W) (S : Finset J) :
    (((noisyRows μ u S).iid 3).iid 3).map (packNine W J) =
      noisyRows (tripleLaw (tripleLaw μ)) (tripleMap (tripleMap u)) S := by
  rw [← pack_three_law,← pack_three_law,Law.iid_map,Law.map_comp]
  rfl

end Juntas
