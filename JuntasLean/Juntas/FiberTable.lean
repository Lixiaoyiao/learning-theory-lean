import Juntas.StarTable

/-! An uncompressed, explicitly indexed table. All entries, even
zero-weight ones, have an invertible affine map. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE.Template
open Formula AffineTable
variable {B C H q : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
    (σ : Noise E B) (m : Moduli B C H q)

set_option synthInstance.maxSize 1024

abbrev Index (H q : ℕ) := Panels H q × Pads (ZMod q)

def baseTable : Maps σ C q (Index H q) :=
  (panels σ m).copies maskWord mask_affine

def labelTable (b : Bool) : Maps σ C q (Index H q) :=
  if b then (baseTable σ m).post (IsAffine.translate (complement H q))
  else baseTable σ m

def table (b : Bool) : Maps σ C q (Index H q) :=
  (labelTable σ m b).scale (2/(Fintype.card (Nine (ZMod q)):ℝ)) (by positivity)

theorem base_cost : Cheap σ C q (baseTable σ m) 29 := (panels_cost σ m).copies _

theorem label_cost (b : Bool) : Cheap σ C q (labelTable σ m b) 29 := by
  cases b
  · exact base_cost σ m
  exact (base_cost σ m).post (IsAffine.translate (complement H q))

theorem table_cost (b : Bool) : Cheap σ C q (table σ m b) 30 := by
  have hh : Fintype.card (Nine (ZMod q)) < width E q := by
    rw [nine_card]; unfold width; omega
  exact (label_cost σ m b).scale (by positivity) (two.div (Builds.nat hh) roomy) roomy

variable (i : Domain σ C)

theorem base_eval (g : Nine (ZMod q) → ℝ) :
    (baseTable σ m).integrate i (nineLaw (source σ i)) (input9 σ q) g = fiber H false g := by
  rw [baseTable,copies_eval]
  simp_rw [mask_sum]
  have hh := panels_eval σ m i (fun t => ∑ y, g (fill t y))
  refine hh.trans ?_
  rw [star_sum m,fiber,split_sum]
  apply sum_congr rfl
  intro z _
  simp only [label,project_fill]
  cases LWE.flag H z <;> simp

theorem label_eval (b : Bool) (g : Nine (ZMod q) → ℝ) :
    (labelTable σ m b).integrate i (nineLaw (source σ i)) (input9 σ q) g = fiber H b g := by
  cases b
  · exact base_eval σ m i g
  rw [labelTable,if_pos rfl,post_eval,base_eval]
  exact fiber_swap m false g

theorem table_eval (b : Bool) (g : Nine (ZMod q) → ℝ) :
    (table σ m b).integrate i (nineLaw (source σ i)) (input9 σ q) g =
      2 / (Fintype.card (Nine (ZMod q)):ℝ) * fiber H b g := by
  rw [table,scale_eval,label_eval]

theorem total (b : Bool) : ∑ x, (table σ m b).weight i x = 1 := by
  have he := table_eval σ m i b (fun _ => 1)
  rw [div_mul_eq_mul_div,fiber_size m,div_self (by positivity)] at he
  simpa only [integrate,Law.mean_const,mul_one] using he

def indices (b : Bool) : Law (Index H q) where
  w := (table σ m b).weight i
  nonneg := (table σ m b).nonneg i
  total := total σ m i b

theorem pointwise (b : Bool) (x : Nine (ZMod q)) :
    ((indices σ m i b).bind fun a => (nineLaw (source σ i)).map
      (fun e => (table σ m b).map a (input9 σ q e))).w x =
    if label H x = b then (2:ℝ)/q^9 else 0 := by
  let g := fun y : Nine (ZMod q) => @ite ℝ (y = x) (Classical.propDecidable _) 1 0
  rw [← Law.prob_point,Law.prob,Law.mean_bind]
  simp only [Law.mean_map]
  refine (table_eval σ m i b g).trans ?_
  rw [fiber,sum_eq_single x,nine_card,Nat.cast_pow]
  · by_cases hx : label H x = b <;> simp [hx,g]
  · intro y _ hn; simp [hn,g]
  simp

end Juntas.LWE.Template
