import LeanPapers.LowRankCuts.EmbeddedDNFFiber

/-! Fourier masking commutes with embedding a tail function in a full cube. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

variable {H I V : Type*} [Fintype H] [Fintype I] [Fintype V]
  [DecidableEq H] [DecidableEq I] [DecidableEq V]

def tailGraph (e : H ⊕ I ≃ V) (adj : V → V → Prop) : I → I → Prop :=
  fun i j => adj (e (.inr i)) (e (.inr j))

theorem walsh_join_layout (e : H ⊕ I ≃ V) (h a : Cube H) (x s : Cube I) :
    walsh (joinCube e a s) (joinCube e h x) = walsh a h * walsh s x := by
  unfold walsh
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp [joinCube]

theorem walshCoeff_tailProjection (e : H ⊕ I ≃ V) (f : Cube I → ℝ) (a : Cube H) (s : Cube I) :
    walshCoeff (fun x => f (tailProjection e x)) (joinCube e a s) =
      if a = (fun _ => false) then walshCoeff f s else 0 := by
  let j := joinCubeEquiv e
  let z : Cube H := fun _ => false
  have hz (h : Cube H) : walsh z h = 1 := by simp [z, walsh, walshBit]
  have hm : average (walsh a) = (if a = z then 1 else (0:ℝ)) := by
    simpa only [correlation,hz,mul_one] using walsh_orthonormal a z
  unfold walshCoeff correlation
  rw [← average_equiv j, average_prod]
  change (average fun p : Cube H => average fun q : Cube I =>
    f (tailProjection e (joinCube e p q)) * walsh (joinCube e a s) (joinCube e p q)) = _
  simp only [tailProjection_join, walsh_join_layout]
  have he (p : Cube H) (q : Cube I) : f q * (walsh a p * walsh s q) =
      (f q * walsh s q) * walsh a p := by ring
  simp_rw [he, average_mul_const]
  rw [average_const_mul, hm]
  by_cases h : a = z <;> simp [h,z]

omit [Fintype H] [DecidableEq H] [DecidableEq I] [DecidableEq V] in
theorem cliqueMode_join_layout (e : H ⊕ I ≃ V) (adj : V → V → Prop) (s : Cube I) :
    cliqueMode adj (joinCube e (fun _ => false) s) ↔ cliqueMode (tailGraph e adj) s := by
  constructor
  · intro hc u hu v hv hne
    have hmem (i : I) (hi : i ∈ modeSupport s) :
        e (.inr i) ∈ modeSupport (joinCube e (fun _ => false) s) := by
      simp only [modeSupport, Finset.mem_filter, Finset.mem_univ, true_and, joinCube, e.symm_apply_apply,
        Sum.elim_inr] at hi ⊢
      exact hi
    exact hc _ (hmem u hu) _ (hmem v hv) (fun h => hne (Sum.inr.inj (e.injective h)))
  · intro hc u hu v hv hne
    obtain ⟨i,rfl⟩ := e.surjective u
    obtain ⟨j,rfl⟩ := e.surjective v
    change e i ≠ e j at hne
    have hi : Sum.elim (fun _ : H => false) s i = true := by
      simpa [modeSupport, joinCube] using hu
    have hj : Sum.elim (fun _ : H => false) s j = true := by
      simpa [modeSupport, joinCube] using hv
    cases i with
    | inl i => cases hi
    | inr i =>
      cases j with
      | inl j => cases hj
      | inr j =>
        exact hc i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
          j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
          (fun hh => hne (congrArg (fun u : I => e (.inr u)) hh))

theorem realWalshExpansion_clique_tailProjection (e : H ⊕ I ≃ V) (adj : V → V → Prop)
    (f : Cube I → ℝ) (y : Cube V) :
    realWalshExpansion (retainedRealModes (cliqueMode adj)
      (walshCoeff (fun x => f (tailProjection e x)))) y =
    realWalshExpansion (retainedRealModes (cliqueMode (tailGraph e adj)) (walshCoeff f)) (tailProjection e y) := by
  let z : Cube H := fun _ => false
  let j := joinCubeEquiv e
  let h := headProjection e y
  let x := tailProjection e y
  have hy : joinCube e h x = y := j.apply_symm_apply y
  unfold realWalshExpansion
  rw [← j.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have hterm (a : Cube H) :
      retainedRealModes (cliqueMode adj)
          (walshCoeff (fun x => f (tailProjection e x))) (j (a,s)) * walsh (j (a,s)) y =
        if a = z then
          retainedRealModes (cliqueMode (tailGraph e adj)) (walshCoeff f) s * walsh s x
        else 0 := by
    have hc := walshCoeff_tailProjection e f a s
    change walshCoeff (fun x => f (tailProjection e x)) (j (a,s)) = _ at hc
    by_cases ha : a=z
    · subst a
      rw [if_pos rfl,retainedRealModes,hc,if_pos rfl,← hy]
      have he : walsh (j (z,s)) (joinCube e h x) = walsh s x := by
        change walsh (joinCube e z s) (joinCube e h x) = _
        rw [walsh_join_layout,show walsh z h = 1 by simp [z,walsh,walshBit],one_mul]
      rw [he,retainedRealModes]
      have hi : cliqueMode adj (j (z,s)) ↔ cliqueMode (tailGraph e adj) s := cliqueMode_join_layout e adj s
      by_cases hh : cliqueMode (tailGraph e adj) s
      · rw [if_pos (hi.mpr hh),if_pos hh]
      · rw [if_neg (mt hi.mp hh),if_neg hh]
    · rw [if_neg ha,retainedRealModes,hc,if_neg ha]
      split <;> simp
  simp only [hterm,Finset.sum_ite_eq',Finset.mem_univ,if_true,x]

theorem embeddedMaskedClusterExpansion {N : Type*} (e : H ⊕ I ≃ V) (adj : V → V → Prop)
    (C : N → Conjunction I) (U : Finset N) (y : Cube V) :
    realWalshExpansion (retainedRealModes (cliqueMode adj)
      (walshCoeff (centeredCluster (fun i => embedTailConjunction e (C i)) U))) y =
    realWalshExpansion (retainedRealModes (cliqueMode (tailGraph e adj))
      (walshCoeff (centeredCluster C U))) (tailProjection e y) := by
  have h := funext (centeredCluster_embedTail e C U)
  rw [h]
  exact realWalshExpansion_clique_tailProjection e adj (centeredCluster C U) y

end
end LeanPapers.LowRankCuts
