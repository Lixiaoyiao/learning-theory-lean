import LeanPapers.LowRankCuts.ClusterTrees
import LeanPapers.LowRankCuts.EnvelopeMoments
import LeanPapers.DirectSums.Risk.Finite

/-! Independent sampling of centers and the component-size bound in B.12. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical
open LeanPapers.DirectSums.Risk (Law)

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def rootedConnected (R : V → V → Prop) (F : Finset V) (v : V) : Prop :=
  v ∈ F ∧ ∀ u ∈ F, Relation.ReflTransGen (fun a b => a ∈ F ∧ b ∈ F ∧ R a b) v u

omit [Fintype V] in
theorem rootedConnected_subset_card (R : V → V → Prop) (F : Finset V) (v : V)
    (hF : rootedConnected R F v) (k : ℕ) (hk : k+1 ≤ F.card) :
    ∃ S ⊆ F, S.card = k+1 ∧ rootedConnected R S v := by
  induction k with
  | zero =>
    refine ⟨{v}, Finset.singleton_subset_iff.mpr hF.1, by simp, Finset.mem_singleton_self _, ?_⟩
    intro u hu
    rw [Finset.mem_singleton.mp hu]
  | succ k ih =>
    obtain ⟨S, hS, hsc, hvS, hreach⟩ := ih (by omega)
    have hn : ¬F ⊆ S := by
      intro h
      have hle := Finset.card_le_card h
      omega
    obtain ⟨x, hxF, hxS⟩ := Finset.not_subset.mp hn
    obtain ⟨p, q, hpS, hqS, _, hqF, hpq⟩ := crossing_edge_of_reach (fun x => x∈S)
      (hF.2 x hxF) hvS hxS
    refine ⟨insert q S, Finset.insert_subset hqF hS, by rw [Finset.card_insert_of_notMem hqS, hsc],
      Finset.mem_insert_of_mem hvS, ?_⟩
    have hh (t) (ht : t ∈ S) : Relation.ReflTransGen
        (fun a b => a ∈ insert q S ∧ b ∈ insert q S ∧ R a b) v t :=
      Relation.ReflTransGen.mono (fun _ _ he =>
        ⟨Finset.mem_insert_of_mem he.1, Finset.mem_insert_of_mem he.2.1, he.2.2⟩) (hreach t ht)
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact (hh p hpS).tail ⟨Finset.mem_insert_of_mem hpS, Finset.mem_insert_self _ _, hpq⟩
    · exact hh u hu'

private theorem uniform_tree_mass_le (R : V → V → Prop) (q : ℝ) (hq : 0 ≤ q) (d : ℕ)
    (hdeg : ∀ u, Fintype.card {v // R u v} ≤ d) (hsmall : 4*q*d ≤ 1/2)
    (k : ℕ) (u : V) : ClusterTree.total R (fun _ => 2*q) k u ≤ 4*q := by
  induction k generalizing u with
  | zero => rw [ClusterTree.total_zero]; linarith
  | succ k ih =>
    rw [ClusterTree.total_succ]
    have hcard : (Fintype.card {v // R u v}:ℝ) ≤ d := by exact_mod_cast hdeg u
    have hbound : (∑ _ : {v // R u v}, (4*q:ℝ)) ≤ (1:ℝ)/2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (mul_comm _ _)).trans hsmall
    have hprod : (∏ v : {v // R u v}, (1+ClusterTree.total R (fun _ => 2*q) k v.1)) ≤ 2 := by
      calc
        _ ≤ Real.exp (∑ _ : {v // R u v}, (4*q:ℝ)) := by
          rw [Real.exp_sum]
          apply Finset.prod_le_prod
          · intro v _
            have ht : 0 ≤ ClusterTree.total R (fun _ => 2*q) k v.1 := Finset.sum_nonneg
              (fun x _ => ClusterTree.weight_nonneg R _ (fun _ => by positivity) k v.1 x)
            linarith
          · intro v _
            linarith [ih v.1, Real.add_one_le_exp (4*q)]
        _ ≤ Real.exp (1/2) := Real.exp_le_exp.mpr hbound
        _ ≤ 2 := by
          have h := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
          norm_num at h ⊢
          exact h
    have h := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2*q)
    linarith

private theorem fixed_connected_sets_mass (R : V → V → Prop) (q : ℝ) (hq : 0 ≤ q) (d : ℕ)
    (hdeg : ∀ u, Fintype.card {v // R u v} ≤ d) (hsmall : 4*q*d ≤ 1/2)
    (k : ℕ) (hk : 0 < k) (u : V) (F : Finset (Finset V))
    (hF : ∀ S ∈ F, S.card = k+1 ∧ rootedConnected R S u) :
    (∑ S ∈ F, q^S.card) ≤ q * dyadicMass k := by
  have hS (S : Finset V) (hs : S ∈ F) : 2 ≤ S.card ∧ S.card - 1 ≤ Fintype.card V ∧ rootedConnected R S u := by
    obtain ⟨hc, hr⟩ := hF S hs
    have hcard := Finset.card_le_univ S
    exact ⟨by omega, by omega, hr⟩
  have htree := ClusterTree.connected_sum_le R (fun _ => 2*q) (fun _ => by positivity) u F
    (Fintype.card V) hS
  simp only [Finset.prod_const] at htree
  have hmass : (∑ S ∈ F, (2*q)^S.card) ≤ 2*q := by
    linarith [uniform_tree_mass_le R q hq d hdeg hsmall (Fintype.card V) u]
  calc
    _ = dyadicMass (k+1) * ∑ S ∈ F, (2*q)^S.card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hs
      rw [(hF S hs).1, mul_pow, dyadicMass, inv_mul_cancel_left₀ (by positivity)]
    _ ≤ dyadicMass (k+1)*(2*q) := mul_le_mul_of_nonneg_left hmass (dyadicMass_pos _).le
    _ = _ := by rw [dyadicMass_add]; norm_num [dyadicMass]; ring

variable {P : Type*} [Fintype P]

private theorem expect_finset_sum {Ω A : Type*} [Fintype Ω] (p : Law Ω) (S : Finset A)
    (f : A → Ω → ℝ) : p.expect (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, p.expect (f i) := by
  simp only [Law.expect, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem all_centers_selected_mass (p : Law P) (selected : P → Bool) {q : ℝ}
    (hmean : p.expect (indicator (fun x => selected x = true)) = q) (S : Finset V) :
    (Law.pi (fun _ : V => p)).expect (indicator (fun z => ∀ v ∈ S, selected (z v) = true)) = q^S.card := by
  let f (v : V) (x : P) : ℝ := if v ∈ S then indicator (fun x => selected x = true) x else 1
  have h (z : V → P) : indicator (fun z => ∀ v ∈ S, selected (z v) = true) z = ∏ v, f v (z v) := by
    by_cases hz : ∀ v ∈ S, selected (z v) = true
    · rw [indicator, if_pos hz]
      symm
      apply Finset.prod_eq_one
      intro v _
      by_cases hv : v ∈ S
      · simp only [f, if_pos hv, indicator, if_pos (hz v hv)]
      · simp only [f, if_neg hv]
    · push Not at hz
      obtain ⟨v, hv, hz⟩ := hz
      have he : f v (z v) = 0 := by simp only [f, if_pos hv, indicator, if_neg hz]
      rw [Finset.prod_eq_zero (f := fun v => f v (z v)) (Finset.mem_univ v) he]
      rw [indicator, if_neg (fun h => hz (h v hv))]
  have hf (v : V) : p.expect (f v) = if v ∈ S then q else 1 := by
    by_cases hv : v ∈ S
    · have he : f v = indicator (fun x => selected x = true) := funext (fun _ => if_pos hv)
      rw [he, hmean, if_pos hv]
    · have he : f v = (fun _ => 1) := funext (fun _ => if_neg hv)
      rw [he, Law.expect_const, if_neg hv]
  have he : indicator (fun z : V → P => ∀ v ∈ S, selected (z v) = true) = (fun z => ∏ v, f v (z v)) :=
    funext h
  rw [he]
  rw [Law.expect_pi]
  simp_rw [hf]
  rw [← Finset.prod_filter]
  simp

/-- Failure probability for the independent selection of centers. The
support law can carry additional independent marks: only its probability
of selecting a center is used. The rooted-tree overcount at weight `2q`
gives the same `|V| q 2⁻ᵏ` estimate as the ordered-tree-shape count. -/
theorem large_selectedComponent_probability (R : V → V → Prop)
    (p : Law P) (selected : P → Bool) {q : ℝ} (hq : 0 ≤ q)
    (hmean : p.expect (indicator (fun x => selected x = true)) = q)
    (d : ℕ) (hdeg : ∀ u, Fintype.card {v // R u v} ≤ d) (hsmall : 4*q*d ≤ 1/2)
    (k : ℕ) (hk : 0 < k) :
    (Law.pi (fun _ : V => p)).expect (indicator (fun z =>
      ∃ F : Finset V, k < F.card ∧ (∃ v, rootedConnected R F v) ∧
        ∀ v ∈ F, selected (z v) = true)) ≤ (Fintype.card V:ℝ)*q*dyadicMass k := by
  let bad (z : V → P) := ∃ F : Finset V, k < F.card ∧ (∃ v, rootedConnected R F v) ∧
        ∀ v ∈ F, selected (z v) = true
  let F (v : V) := Finset.univ.filter (fun S => S.card = k+1 ∧ rootedConnected R S v)
  let I (S : Finset V) := indicator (fun z : V → P => ∀ v ∈ S, selected (z v) = true)
  have hI (S z) : 0 ≤ I S z := by unfold I indicator; split <;> norm_num
  have hp (z : V → P) : indicator bad z ≤ ∑ v, ∑ S ∈ F v, I S z := by
    by_cases hz : bad z
    · rw [indicator, if_pos hz]
      obtain ⟨A, hA, ⟨v, hv⟩, hsel⟩ := hz
      obtain ⟨S, hS, hs, hconn⟩ := rootedConnected_subset_card R A v hv k (by omega)
      have hf : S ∈ F v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hconn⟩
      have hi : I S z = 1 := by
        have hs' : ∀ u ∈ S, selected (z u) = true := fun u hu => hsel u (hS hu)
        change indicator (fun y => ∀ u ∈ S, selected (y u) = true) z = 1
        rw [indicator, if_pos hs']
      rw [← hi]
      exact (Finset.single_le_sum (s := F v) (f := fun S => I S z) (fun S _ => hI S z) hf).trans
        (Finset.single_le_sum (f := fun v => ∑ S ∈ F v, I S z)
          (fun _ _ => Finset.sum_nonneg (fun S _ => hI S z)) (Finset.mem_univ v))
    · rw [indicator, if_neg hz]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hI _ _))
  refine (Law.expect_mono _ hp).trans ?_
  rw [Law.expect_sum]
  simp_rw [expect_finset_sum]
  calc
    _ ≤ ∑ _v : V, q * dyadicMass k := by
      apply Finset.sum_le_sum
      intro v _
      have hS (S : Finset V) : (Law.pi (fun _ : V => p)).expect (I S) = q^S.card :=
        all_centers_selected_mass p selected hmean S
      simp only [hS]
      exact fixed_connected_sets_mass R q hq d hdeg hsmall k hk v (F v)
        (fun _ hs => (Finset.mem_filter.mp hs).2)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

end
end LeanPapers.LowRankCuts
