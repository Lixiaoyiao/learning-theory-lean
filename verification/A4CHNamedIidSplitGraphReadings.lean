import A4CHNamedIidSplitBayesGeometry

/-! Actual split-product Bayes point readings from component graph
lookups and the product graph's tuple evaluation law. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Product readout compatibility on the genuinely split train/test
input tuple and the actual component graph values. -/
def NamedSplitProductLookup (Γ : B) (r : ℕ) (g G : bSet B) (target : Θ → bSet B) : Prop :=
  ∀ a c : Fin r → bSet B, ∀ θ : Fin r → Θ, ∀ u : Fin r → bSet B,
    Γ ⊓ (⨅ i, bSet.pair (bSet.pair (target (θ i)) (bSet.pair (a i) (c i))) (u i) ∈ᴮ g) ≤
      bSet.pair (bSet.pair (atomicTupleName r (fun i => target (θ i))) (namedSplitTuple r a c))
        (atomicTupleName r u) ∈ᴮ G

private theorem typed_graph_lookup {D : B} {A Y G key : bSet B}
    (hf : D ≤ bSet.is_function A Y G) (hkey : D ≤ key ∈ᴮ A) :
    ∃ y : bSet B, D ≤ bSet.pair key y ∈ᴮ G := by
  have h := (le_inf ((bSet.is_total_of_is_function hf).trans (iInf_le _ key)) hkey).trans bv_imp_elim
  obtain ⟨u,hu⟩ := bSet.exists_convert h (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  exact ⟨u,hu.trans inf_le_right⟩

set_option maxHeartbeats 1500000 in
/-- Decode genuine mixed split tuple names and read them in both the
actual base and actual product graphs. -/
theorem HasNamedIidSplitPatternReadings.of_graphLookups {Γ : B} (r : ℕ)
    (S X T obs₁ lab₁ obs lab A Y : bSet B) (t : Θ → bSet B)
    (hTar : ∀ θ, Γ ≤ t θ ∈ᴮ T)
    (hObs : Γ ≤ bSet.is_function (bSet.prod T (bSet.prod S X)) A obs₁)
    (hLab : Γ ≤ bSet.is_function (bSet.prod T (bSet.prod S X)) Y lab₁)
    (hObsFunc : Γ ≤ bSet.is_func obs) (hLabFunc : Γ ≤ bSet.is_func lab)
    (hObsCompat : NamedSplitProductLookup Γ r obs₁ obs t)
    (hLabCompat : NamedSplitProductLookup Γ r lab₁ lab t) :
    HasNamedIidSplitPatternReadings Γ r (namedSplitCarrier r S X) obs lab
      (fun _ => bSet.prod S X) (fun _ => obs₁) (fun _ => lab₁) (fun _ => t) := by
  intro z
  let D := Γ ⊓ (z ∈ᴮ namedSplitCarrier r S X)
  have hD : D ≤ Γ := inf_le_left
  have hz : D ≤ z ∈ᴮ namedSplitCarrier r S X := inf_le_right
  obtain ⟨a',ha',c',hc',he⟩ := bSet.mem_prod_iff₂.mp hz
  obtain ⟨a,ha,hA⟩ := namedIidCylinder_exists_tuple r (fun _ => S) a' ha'
  obtain ⟨c,hc,hC⟩ := namedIidCylinder_exists_tuple r (fun _ => X) c' hc'
  have hKey : D ≤ z =ᴮ namedSplitTuple r a c := bSet.bv_trans he (bSet.pair_congr hA hC)
  let p (i : Fin r) := bSet.pair (a i) (c i)
  have hp (i : Fin r) : D ≤ p i ∈ᴮ bSet.prod S X := bSet.prod_mem (ha i) (hc i)
  have ht (θ : Θ) (i : Fin r) : D ≤ bSet.pair (t θ) (p i) ∈ᴮ bSet.prod T (bSet.prod S X) :=
    bSet.prod_mem (hD.trans (hTar θ)) (hp i)
  have hO (i : Fin r) (θ : Θ) := typed_graph_lookup (hD.trans hObs) (ht θ i)
  have hL (i : Fin r) (θ : Θ) := typed_graph_lookup (hD.trans hLab) (ht θ i)
  choose u hu using hO
  choose v hv using hL
  have hPair (θ : Fin r → Θ) : D ≤ bSet.pair (atomicTupleName r (fun i => t (θ i))) (namedSplitTuple r a c) =ᴮ
      bSet.pair (atomicTupleName r (fun i => t (θ i))) z :=
    bSet.pair_congr bSet.bv_refl (bSet.bv_symm hKey)
  let R : NamedIidPatternReading D r (namedSplitCarrier r S X) obs lab
      (fun _ => bSet.prod S X) (fun _ => obs₁) (fun _ => lab₁) (fun _ => t) z :=
    ⟨p,u,v,hz,hp,fun _ => hD.trans (hObs.trans (inf_le_left.trans inf_le_left)),
      fun _ => hD.trans (hLab.trans (inf_le_left.trans inf_le_left)),hD.trans hObsFunc,hD.trans hLabFunc,hu,hv,
      fun θ => bSet.mem_congr (bSet.pair_congr (hPair θ) bSet.bv_refl) bSet.bv_refl
        ((le_inf hD (le_iInf (fun i => hu i (θ i)))).trans (hObsCompat a c θ (fun i => u i (θ i)))),
      fun θ => bSet.mem_congr (bSet.pair_congr (hPair θ) bSet.bv_refl) bSet.bv_refl
        ((le_inf hD (le_iInf (fun i => hv i (θ i)))).trans (hLabCompat a c θ (fun i => v i (θ i))))⟩
  exact ⟨R,a,c,hKey,fun _ => bSet.bv_refl⟩

#print axioms HasNamedIidSplitPatternReadings.of_graphLookups

end A4CH
