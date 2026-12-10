import LeanPapers.DirectSums.PACWidthSeed
import LeanPapers.DirectSums.StaggeredLocalCover

/-! Compression endpoint cases and agreement with the local-cover spectrum. -/

namespace LeanPapers.DirectSums.Lists

/-- At a finite alphabet, an exact local-cover threshold together with
a same-width compression upper bound determines the compression width. -/
theorem ExactPolynomialCover.exactCompression_of_compressible
    {X Y : Type} [Fintype Y] {F : PartialClass X Y} {a : ℕ}
    (hP : ExactPolynomialCover F a) (hB : Compressible F a) : ExactCompression F a :=
  ⟨hP.1,hB,fun k hk hC => hP.2.2 k hk hC.polynomialCover⟩

/-- At the upper endpoint the marginal and product polynomial-cover
thresholds and constant-record compression thresholds agree. -/
theorem exists_matching_localCover_compression_upper {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (X : Type) (F : PartialClass X (Fin a)) (G : PartialClass X (Fin b)),
      Nondegenerate F ∧ Nondegenerate G ∧ ExactPolynomialCover F a ∧
      ExactPolynomialCover G b ∧ ExactPolynomialCover (product F G) (a*b) ∧
      ExactCompression F a ∧ ExactCompression G b ∧ ExactCompression (product F G) (a*b) := by
  have hmax : max a b ≤ a*b := by
    apply max_le
    · simpa using (Nat.mul_le_mul_left a hb)
    · simpa using (Nat.mul_le_mul_right b ha)
  obtain ⟨X,F,G,hFn,hGn,hFP,hGP,hPP⟩ :=
    Staggered.exists_localCover_product_width ha hb le_rfl le_rfl hmax
  have hFB : ExactCompression F a :=
    hFP.exactCompression_of_compressible (by simpa using compressible_full_alphabet F)
  have hGB : ExactCompression G b :=
    hGP.exactCompression_of_compressible (by simpa using compressible_full_alphabet G)
  exact ⟨X,F,G,hFn,hGn,hFP,hGP,hPP,hFB,hGB,
    hPP.exactCompression_of_compressible (compressible_product hFB.2.1 hGB.2.1)⟩

/-- Both compression endpoints coincide when one factor has compression
width one, and can be realized by total factors of PAC width one on
countable discrete domains and alphabets. -/
theorem exists_compression_endpoints_unit_factor {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hunit : a = 1 ∨ b = 1) :
    ∃ (X Z Y V : Type) (F : PartialClass X Y) (G : PartialClass Z V),
      Countable X ∧ Countable Z ∧ Countable Y ∧ Countable V ∧ Nondegenerate F ∧ Nondegenerate G ∧
      (∀ f ∈ F, ∀ x, ∃ y, f x = some y) ∧ (∀ g ∈ G, ∀ z, ∃ v, g z = some v) ∧
      ExactCompression F a ∧ ExactCompression G b ∧ pacListWidth F = 1 ∧ pacListWidth G = 1 ∧
      ExactCompression (product F G) (a*b) := by
  obtain ⟨X,P,hX,hP,hBP,hKP⟩ := exists_countable_pacList_one_compression_seed a ha
  obtain ⟨Z,Q,hZ,hQ,hBQ,hKQ⟩ := exists_countable_pacList_one_compression_seed b hb
  obtain ⟨Y,F,hY,hFn,hFt,hBF,hKF⟩ :=
    realize_pacListWidth_of_countable_seed hBP hKP hP Nat.one_pos ha
  obtain ⟨V,G,hV,hGn,hGt,hBG,hKG⟩ :=
    realize_pacListWidth_of_countable_seed hBQ hKQ hQ Nat.one_pos hb
  letI := hX
  letI := hZ
  refine ⟨X ⊕ ℕ,Z ⊕ ℕ,Y,V,F,G,inferInstance,inferInstance,hY,hV,hFn,hGn,hFt,hGt,
    hBF,hBG,by simpa using hKF,by simpa using hKG,
    Nat.mul_pos ha hb,compressible_product hBF.2.1 hBG.2.1,?_⟩
  intro k hk hC
  obtain ⟨f,hf,x,y,hy⟩ := hFn
  obtain ⟨g,hg,z,v,hv⟩ := hGn
  have ha' := hBF.2.2 k hk (compressible_projectLeft hg hv hC)
  have hb' := hBG.2.2 k hk (compressible_projectRight hf hy hC)
  rcases hunit with h | h
  · simpa [h] using hb'
  · simpa [h] using ha'

/-- In the discrete convention a finite product compression width
bounds the product of the marginal PAC widths as well as both
marginal compression widths. -/
theorem compression_product_lower_of_discrete_pac
    {X Y Z V : Type} {F : PartialClass X Y} {G : PartialClass Z V}
    {a b k l c : ℕ} (hFn : Nondegenerate F) (hGn : Nondegenerate G)
    (hF : ExactCompression F a) (hG : ExactCompression G b)
    (hKF : ExactPACListWidth F k) (hKG : ExactPACListWidth G l)
    (hprod : ExactCompression (product F G) c) :
    max (max a b) (k*l) ≤ c := by
  have hPAC := hprod.pacListWidth_le
  rw [pacListWidth_product hFn hGn,pacListWidth_eq_of_exact hKF,pacListWidth_eq_of_exact hKG,
    ← Nat.cast_mul] at hPAC
  have hTerm : k*l ≤ c := by exact_mod_cast hPAC
  obtain ⟨f,hf,x,y,hy⟩ := hFn
  obtain ⟨g,hg,z,v,hv⟩ := hGn
  exact max_le (compression_bounds hF hG hprod hf hy hg hv).1 hTerm


/-- The finite-label compression endpoints agree in the saturated case
where both marginal PAC widths equal their compression widths. This
case is realized by total, countable finite-prefix classes. -/
theorem exists_finite_label_endpoints_saturated {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ F : PartialClass ℕ (Fin a), ∃ G : PartialClass ℕ (Fin b),
      (∀ f ∈ F, ∀ x, ∃ y, f x = some y) ∧ (∀ g ∈ G, ∀ z, ∃ v, g z = some v) ∧
      ExactCompression F a ∧ ExactCompression G b ∧ ExactPACListWidth F a ∧
      ExactPACListWidth G b ∧ ExactCompression (product F G) (a*b) := by
  let x : Fin a := ⟨0,ha⟩
  let y : Fin b := ⟨0,hb⟩
  let F := finitePrefixAlphabet x
  let G := finitePrefixAlphabet y
  have total {m : ℕ} (d : Fin m) (f : ℕ → Option (Fin m))
      (hf : f ∈ finitePrefixAlphabet d) (i : ℕ) : ∃ z, f i = some z := by
    obtain ⟨word,rfl⟩ := hf
    exact ⟨_,rfl⟩
  have hComp : ExactCompression (product F G) (a*b) :=
    (exactWidths_of_cartesianShatters (Nat.mul_pos ha hb) (by simp)
      (fun n => (finitePrefixAlphabet_shatters x n).align
        (finitePrefixAlphabet_shatters y n))).2
  exact ⟨F,G,total x,total y,(finitePrefixAlphabet_exact x).2,(finitePrefixAlphabet_exact y).2,
    finitePrefixAlphabet_exactPACListWidth x,finitePrefixAlphabet_exactPACListWidth y,hComp⟩

end LeanPapers.DirectSums.Lists
