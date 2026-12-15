import Juntas.Diffuse

/-! Finite repair and class rescaling at the parameters of the paper. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {B C H q : ℕ} [NeZero C] {E : Type} [Fintype E]
    (σ : Noise E B) (m : Moduli B C H q)

def routeK (C : ℕ) [NeZero C] (a : Fin H) (z : Bool) :=
  if z then driftK σ C a else plainK σ C a

structure Repaired (σ : Noise E B) (C H : ℕ) [NeZero C] where
  W : Fin H → ℝ
  π : Fin H → Law Bool
  interior : ∀ a, 0 < (π a).w false → mid (radius C) a
  boundary : ∀ a, 0 < (π a).w true → ¬mid (2*radius C) a
  reserve : ∀ a, 1/2 ≤ W a
  balanced : ClassUniform C W
  precise : ∀ t, |scatter W (fun a => (π a).bind (routeK σ C a)) t - 1| ≤ tolerance C σ.p

include m in
theorem repaired_data (hp : 1/(2*C:ℝ) ≤ σ.p) :
    ∃ A : Repaired σ C H,
      A.W = adjusted m.divH (rawWeight (plain C) (plainK σ C) (σ.p^3)) ∧
      ∀ a z, (A.π a).w z = branchWeight (plain C) (plainK σ C) (σ.p^3) a z := by
  have hc := NeZero.pos C
  have hp' := p_pos σ hc hp
  obtain ⟨w,π,hw₀,hπ,hw,he,ha,hb,hk⟩ := edge_data (plain C) (plainK σ C) (driftK σ C)
    (by positivity : 0 < σ.p^3) (by positivity : (0:ℝ) < (C:ℝ)^23)
    (plain_range C) (load_le σ m.bound) (load_missing σ m.bound)
    (total_missing σ m.bound H) (leakage σ m)
  obtain ⟨hδ,hu⟩ := tolerance_range σ m hp
  have hL : 0 < H / C := lt_of_lt_of_le (by positivity) m.many
  have hl : (C:ℝ)^23 ≤ ((H / C : ℕ):ℝ) := by exact_mod_cast m.many
  have htot : ∑ a, (w a - 1) ≤ tolerance C σ.p * ((H/C : ℕ) : ℝ) := by
    refine he.trans ?_
    rw [tolerance,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  obtain ⟨v,hv₀,hv,hsv⟩ := rescale_data m.divH hL hw hδ htot
  refine ⟨⟨v,π,?_,?_,?_,hv,?_⟩,hv₀.trans (congrArg (adjusted m.divH) hw₀),hπ⟩
  · intro a hh
    have hf := ha a hh
    by_contra h
    simp [plain,h] at hf
  · intro a hh hx
    exact (hb a hh).ne (load_deep σ m.bound a hx)
  · intro a
    exact le_trans (by nlinarith [hw a] : 1/2 ≤ (1-tolerance C σ.p)*w a) (hsv a).1
  intro t
  let K := fun a => (π a).bind (routeK σ C a)
  have hh : 1 ≤ scatter w K t ∧ scatter w K t ≤ 1 + tolerance C σ.p := hk t
  have hs := scatter_scale (K := K) hsv t
  change |scatter v K t - 1| ≤ _
  rw [abs_le]
  constructor
  · nlinarith [hh.1,hs.1]
  linarith [hs.2,hh.2]

include m in
theorem repaired_exists (hp : 1/(2*C:ℝ) ≤ σ.p) : Nonempty (Repaired σ C H) := by
  obtain ⟨A,_,_⟩ := repaired_data σ m hp
  exact ⟨A⟩

def mode (C : ℕ) (a : Fin H) (z : Bool) (i : Fin (C^23)) :=
  if z then drift C a i else (0:ℤ)

include m in
theorem dest_mode (A : Repaired σ C H) (a : Fin H) (z : Bool) (hz : 0 < (A.π a).w z)
    (e : Tri E) (i : Fin (C^23)) :
    ((dest a (offset C (mode C a z i) (σ.digits e))).val:ℤ) =
      a.val + offset C (mode C a z i) (σ.digits e) := by
  cases z
  · have hx : |offset C 0 (σ.digits e)| < (radius C:ℤ) := by
      simpa [radius] using σ.plain_lt m.bound e
    obtain ⟨t,ht⟩ := plain_safe a (A.interior a hz) _ hx
    simp only [mode,Bool.false_eq_true,if_false,dest_eq ht,ht]
  exact dest_drift σ m (A.boundary a hz) e i

theorem route_mean (a : Fin H) (z : Bool) (g : Fin H → ℝ) :
    (routeK σ C a z).mean g =
    (Law.uniform (Fin (C^23))).mean (fun i => (tripleLaw σ.μ).mean fun e =>
      g (dest a (offset C (mode C a z i) (σ.digits e)))) := by
  cases z
  · simp [routeK,plainK,Law.mean_map,mode]
  simp only [routeK,if_true,driftK,Law.mean_bind,Law.mean_map,mode,driftOut]
  rw [Law.mean_comm]

end Juntas.LWE
