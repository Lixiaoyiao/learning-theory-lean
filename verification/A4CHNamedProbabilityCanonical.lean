import A4CHNamedProductMass
import A4CHNamedGeneralFubini
import A4CHNamedCompletedReferenceLaw
import A4CHNamedGraphOfValues

/-! The rectangle requirement determines a named product probability,
and a probability extension to the completion is determined by its
Borel values. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedProbabilityGraph_eq_of_borel_masses {G : B} {Z sBorel g₁ n₁ g₂ n₂ : bSet B}
    (μ : NamedProbabilityCutReading G Z sBorel g₁ n₁) (ν : NamedProbabilityCutReading G Z sBorel g₂ n₂)
    (fμ : G ≤ bSet.is_function sBorel (roundedCutCarrier B) g₁)
    (fν : G ≤ bSet.is_function sBorel (roundedCutCarrier B) g₂)
    (hMass : ∀ E : bSet B, G ⊓ (E ∈ᴮ sBorel) ≤ μ.mass E =ᴮ ν.mass E) :
    G ≤ g₁ =ᴮ g₂ := by
  have sub {g h n m : bSet B} (a : NamedProbabilityCutReading G Z sBorel g n)
      (b : NamedProbabilityCutReading G Z sBorel h m)
      (fa : G ≤ bSet.is_function sBorel (roundedCutCarrier B) g)
      (hMass : ∀ E : bSet B, G ⊓ (E ∈ᴮ sBorel) ≤ a.mass E =ᴮ b.mass E) :
      G ≤ g ⊆ᴮ h := by
    apply namedEvent_subset_of_mem
    intro p
    let D := G ⊓ (p ∈ᴮ g)
    have hp : D ≤ p ∈ᴮ bSet.prod sBorel (roundedCutCarrier B) :=
      bSet.mem_of_mem_subset (inf_le_left.trans (fa.trans inf_le_right)) inf_le_right
    obtain ⟨E,hE,q,_,he⟩ := bSet.mem_prod_iff₂.mp hp
    have hm : D ≤ bSet.pair E q ∈ᴮ g := bSet.mem_congr he bSet.bv_refl inf_le_right
    have hLookup : D ≤ G ⊓ (E ∈ᴮ sBorel) := le_inf inf_le_left hE
    have heq := bSet.eq_of_is_function_of_eq (inf_le_left.trans fa)
      bSet.bv_refl hm (hLookup.trans (a.lookup E))
    have hq := bSet.bv_trans heq (hLookup.trans (hMass E))
    exact bSet.mem_congr (bSet.bv_symm (bSet.bv_trans he (bSet.pair_congr bSet.bv_refl hq)))
      bSet.bv_refl (hLookup.trans (b.lookup E))
  exact bSet.subset_ext (sub μ ν fμ hMass) (sub ν μ fν fun E => bSet.bv_symm (hMass E))

theorem namedProductProbability_unique {G : B} {S X σ τ tg tn xg xn jg₁ jn₁ jg₂ jn₂ : bSet B}
    (train : NamedProbabilityCutReading G S σ tg tn) (test : NamedProbabilityCutReading G X τ xg xn)
    (j₁ : NamedProbabilityCutReading G (bSet.prod S X) (namedProductBorel S X σ τ) jg₁ jn₁)
    (j₂ : NamedProbabilityCutReading G (bSet.prod S X) (namedProductBorel S X σ τ) jg₂ jn₂)
    (hTest : G ≤ bSet.is_func xg)
    (f₁ : G ≤ bSet.is_function (namedProductBorel S X σ τ) (roundedCutCarrier B) jg₁)
    (f₂ : G ≤ bSet.is_function (namedProductBorel S X σ τ) (roundedCutCarrier B) jg₂)
    (h₁ : NamedRectangleProductLaw G σ τ train.mass test.mass j₁.mass)
    (h₂ : NamedRectangleProductLaw G σ τ train.mass test.mass j₂.mass) :
    G ≤ jg₁ =ᴮ jg₂ := by
  refine namedProbabilityGraph_eq_of_borel_masses j₁ j₂ f₁ f₂ fun H => ?_
  let D := G ⊓ (H ∈ᴮ namedProductBorel S X σ τ)
  let tr := train.on (show D ≤ G from inf_le_left)
  let te := test.on (show D ≤ G from inf_le_left)
  have h₁D : NamedRectangleProductLaw D σ τ tr.mass te.mass (j₁.on (show D ≤ G from inf_le_left)).mass :=
    fun U V => (inf_le_inf_right _ (inf_le_inf_right _ inf_le_left)).trans (h₁ U V)
  have h₂D : NamedRectangleProductLaw D σ τ tr.mass te.mass (j₂.on (show D ≤ G from inf_le_left)).mass :=
    fun U V => (inf_le_inf_right _ (inf_le_inf_right _ inf_le_left)).trans (h₂ U V)
  obtain ⟨a,_,ha,_,hA⟩ := namedProductBorel_section_integral tr te (j₁.on (show D ≤ G from inf_le_left))
    h₁D (inf_le_left.trans hTest) H inf_le_right
  obtain ⟨b,_,hb,_,hB⟩ := namedProductBorel_section_integral tr te (j₂.on (show D ≤ G from inf_le_left))
    h₂D (inf_le_left.trans hTest) H inf_le_right
  have hIA := namedCanonicalSectionIntegral_eq_of_score tr.finite te le_rfl a
    (fun s => by rw [ha s]; exact bSet.bv_refl)
  have hIB := namedCanonicalSectionIntegral_eq_of_score tr.finite te le_rfl b
    (fun s => by rw [hb s]; exact bSet.bv_refl)
  exact bSet.bv_trans (bSet.bv_symm (bSet.bv_trans hIA hA)) (bSet.bv_trans hIB hB)

theorem namedProbabilityCompletion_unique {G : B} {Z sBorel base n : bSet B}
    (μ : NamedProbabilityCutReading G Z sBorel base n) (C : NamedCompletedReferenceLaw μ)
    {g N : bSet B}
    (ν : NamedProbabilityCutReading G Z (namedCompletedFamily Z sBorel (namedBorelOuterNull Z sBorel μ.mass)) g N)
    (hν : G ≤ bSet.is_function (namedCompletedFamily Z sBorel (namedBorelOuterNull Z sBorel μ.mass)) (roundedCutCarrier B) g)
    (hPres : ∀ E : bSet B, G ⊓ (E ∈ᴮ sBorel) ≤ ν.mass E =ᴮ μ.mass E) :
    G ≤ g =ᴮ C.graph := by
  let R := namedCompletedFamily Z sBorel (namedBorelOuterNull Z sBorel μ.mass)
  refine namedProbabilityGraph_eq_of_borel_masses ν C.reading hν C.is_probability.function fun P => ?_
  let D := G ⊓ (P ∈ᴮ R)
  obtain ⟨Q,E,hQ,hE,hN,hA⟩ := exists_namedCompletedBorel_rep μ
    (show D ≤ G from inf_le_left) (show D ≤ P ∈ᴮ R from inf_le_right)
  have hQ' : D ≤ Q ∈ᴮ R := namedCompletedFamily_contains (inf_le_left.trans μ.finite.sigma) hQ
    (inf_le_left.trans (namedBorelOuterNull_empty μ))
  have hE' : D ≤ E ∈ᴮ R := namedCompletedFamily_contains (inf_le_left.trans μ.finite.sigma) hE
    (inf_le_left.trans (namedBorelOuterNull_empty μ))
  have atMass (p : bSet B → bSet B) (fp : NamedFiniteCutLaw G Z R p)
      (hPres : ∀ U, G ⊓ (U ∈ᴮ sBorel) ≤ p U =ᴮ μ.mass U) : D ≤ p P =ᴮ μ.mass Q := by
    have hZero := bSet.bv_trans ((le_inf inf_le_left hE).trans (hPres E)) hN
    exact bSet.bv_trans ((fp.on (show D ≤ G from inf_le_left)).eq_of_agreesOff inf_le_right hQ' hE' hZero hA)
      ((le_inf inf_le_left hQ).trans (hPres Q))
  exact bSet.bv_trans (atMass ν.mass ν.finite hPres)
    (bSet.bv_symm (atMass C.reading.mass C.reading.finite C.preserves_borel_mass))

#print axioms namedProductProbability_unique
#print axioms namedProbabilityCompletion_unique
end A4CH
