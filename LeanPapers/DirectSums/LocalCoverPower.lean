import LeanPapers.DirectSums.LocalProfile

/-! Exact polynomial local-cover widths of repeated independent factors. -/

namespace LeanPapers.DirectSums.Lists

universe u v
variable {X : Type u} {Y : Type v}

/-- The domain or alphabet of a positive Cartesian power. The exponent is
indexed by its predecessor so that the zeroth index is one copy. -/
def PowerSpace (X : Type u) : ℕ → Type u
  | 0 => X
  | r+1 => PowerSpace X r × X

def powerClass (F : PartialClass X Y) (r : ℕ) :
    PartialClass (PowerSpace X r) (PowerSpace Y r) :=
  match r with
  | 0 => F
  | r+1 => product (powerClass F r) F

def powerGrid (U : Finset X) (r : ℕ) : Finset (PowerSpace X r) :=
  match r with
  | 0 => U
  | r+1 => powerGrid U r ×ˢ U

theorem powerGrid_card (U : Finset X) (r : ℕ) : (powerGrid U r).card = U.card^(r+1) := by
  induction r with
  | zero => exact (pow_one U.card).symm
  | succ r ih =>
    change ((powerGrid U r) ×ˢ U).card = U.card^(r+1+1)
    rw [Finset.card_product, ih, pow_succ U.card (r+1)]

theorem Nondegenerate.powerClass {F : PartialClass X Y} (h : Nondegenerate F) (r : ℕ) :
    Nondegenerate (powerClass F r) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rcases ih with ⟨f,hf,x,y,hfx⟩
    rcases h with ⟨g,hg,z,v,hgz⟩
    refine ⟨fun p : PowerSpace X (r+1) => pairLabels (f p.1) (g p.2),
      ⟨f,hf,g,hg,rfl⟩, (x,z), (y,v), ?_⟩
    change pairLabels (f x) (g z) = some (y,v)
    simp [pairLabels,hfx,hgz]

theorem PolynomialCover.power {F : PartialClass X Y} {a : ℕ} (h : PolynomialCover F a) (r : ℕ) :
    PolynomialCover (powerClass F r) (a^(r+1)) := by
  induction r with
  | zero => simpa [powerClass] using h
  | succ r ih => simpa [powerClass, pow_succ a (r+1)] using polynomialCover_product ih h

/-- Keeping the same marginal support in every factor permits the
finite-grid extraction to be iterated without a scale synchronization hypothesis. -/
theorem localCover_power_extract {F : PartialClass X Y} {a c r : ℕ} (ha : 0 < a)
    {U : Finset X} (h : LocalCover (powerClass F r) (powerGrid U r) (a^(r+1)-1) c) :
    LocalCover F U (a-1) (c*(U.card+1)^r) := by
  induction r with
  | zero => simpa [powerClass, powerGrid] using h
  | succ r ih =>
    have hpos : 0 < a^(r+1+1) := pow_pos ha _
    have hw : a^(r+1+1)-1 < a^(r+1)*a := by rw [← pow_succ]; omega
    have hh : LocalCover (product (powerClass F r) F) (powerGrid U r ×ˢ U)
        (a^(r+1+1)-1) c := h
    rcases finite_grid hw hh with hp | hp
    · exact (ih hp).mono le_rfl (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ r)))
    · exact hp.mono le_rfl (Nat.mul_le_mul_left _
        ((powerGrid_card U r).le.trans (Nat.pow_le_pow_left (Nat.le_succ _) _)))

theorem polynomialCover_power_extract {F : PartialClass X Y} {a r : ℕ} (ha : 0 < a)
    (h : PolynomialCover (powerClass F r) (a^(r+1)-1)) : PolynomialCover F (a-1) := by
  obtain ⟨c,d,h⟩ := h
  refine ⟨c,(r+1)*d+r,?_⟩
  intro U
  have hgrid : (powerGrid U r).card+1 ≤ (U.card+1)^(r+1) := by
    rw [powerGrid_card]
    exact Nat.succ_le_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self U.card) (Nat.succ_ne_zero r))
  refine (localCover_power_extract (r := r) ha (h (powerGrid U r))).mono le_rfl ?_
  rw [pow_add, pow_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgrid _))

/-- Finite part of the exact power law in Theorem C.4. -/
theorem ExactPolynomialCover.power {F : PartialClass X Y} {a : ℕ}
    (h : ExactPolynomialCover F a) (r : ℕ) :
    ExactPolynomialCover (powerClass F r) (a^(r+1)) := by
  refine ⟨pow_pos h.1 _,h.2.1.power r,?_⟩
  intro k hk hcov
  by_contra! hbad
  have hpa := h.1
  have ha : 0 < a-1 := by
    by_contra! h
    have h1 : a = 1 := by omega
    simp [h1] at hbad
    omega
  exact (by omega : ¬a ≤ a-1)
    (h.2.2 _ ha (polynomialCover_power_extract h.1 (hcov.monoWidth (by omega))))

/-- Infinity persists under independent powers of a nondegenerate factor. -/
theorem polynomialWidth_power_infinite {F : PartialClass X Y} (hF : Nondegenerate F)
    (h : polynomialWidth F = ⊤) (r : ℕ) : polynomialWidth (powerClass F r) = ⊤ := by
  cases r with
  | zero => exact h
  | succ r =>
    by_contra ht
    lift polynomialWidth (powerClass F (r+1)) to ℕ using ht with k hk
    have hkpos : 0 < k := by
      have h1 := one_le_polynomialWidth (powerClass F (r+1))
      rw [← hk] at h1
      exact_mod_cast h1
    have hc := (polynomialWidth_le_iff hkpos).mp hk.ge
    have hc' : PolynomialCover (product (powerClass F r) F) k := hc
    obtain ⟨f,hf,x,y,hxy⟩ := hF.powerClass r
    have impossible := (polynomialWidth_le_iff hkpos).mpr (polynomialCover_projectRight hc' hf hxy)
    rw [h] at impossible
    exact (not_le_of_gt (ENat.coe_lt_top k)) impossible

theorem polynomialWidth_power {F : PartialClass X Y} (hF : Nondegenerate F) (r : ℕ) :
    polynomialWidth (powerClass F r) = polynomialWidth F^(r+1) := by
  classical
  by_cases htop : polynomialWidth F = ⊤
  · rw [polynomialWidth_power_infinite hF htop, htop]
    simp [ENat.top_pow]
  · lift polynomialWidth F to ℕ using htop with a ha
    have hap : 0 < a := by
      have h1 := one_le_polynomialWidth F
      rw [← ha] at h1
      exact_mod_cast h1
    have hcert : ExactPolynomialCover F a := by
      refine ⟨hap,(polynomialWidth_le_iff hap).mp ha.ge,?_⟩
      intro k hk hc
      have hb := (polynomialWidth_le_iff hk).mpr hc
      rw [← ha] at hb
      exact_mod_cast hb
    rw [(hcert.power r).polynomialWidth]
    exact_mod_cast rfl

end LeanPapers.DirectSums.Lists
