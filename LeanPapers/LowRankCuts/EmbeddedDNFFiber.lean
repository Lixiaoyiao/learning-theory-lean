import LeanPapers.LowRankCuts.FiberWitnessLift
import LeanPapers.LowRankCuts.HeadFiberDNF

/-! Embedding tail conjunctions and Walsh modes into the learner's cube. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

variable {H I V : Type*} [Fintype H] [Fintype I] [Fintype V]
  [DecidableEq H] [DecidableEq I] [DecidableEq V]

def tailEmbedding (e : H ⊕ I ≃ V) : I ↪ V :=
  ⟨fun i => e (.inr i),fun _ _ h => Sum.inr.inj (e.injective h)⟩

def tailProjection (e : H ⊕ I ≃ V) (x : Cube V) : Cube I :=
  fun i => x (e (.inr i))

def headProjection (e : H ⊕ I ≃ V) (x : Cube V) : Cube H :=
  fun i => x (e (.inl i))

def embedTailConjunction (e : H ⊕ I ≃ V) (c : Conjunction I) : Conjunction V :=
  ⟨c.support.map (tailEmbedding e), fun v => Sum.elim (fun _ => false) c.value (e.symm v)⟩

omit [Fintype H] [Fintype I] [Fintype V] [DecidableEq H] [DecidableEq I] [DecidableEq V] in
@[simp] theorem tailProjection_join (e : H ⊕ I ≃ V) (h : Cube H) (x : Cube I) :
    tailProjection e (joinCube e h x) = x := by
  funext i
  simp [tailProjection,joinCube]

omit [Fintype H] [Fintype I] [Fintype V] [DecidableEq H] [DecidableEq I] [DecidableEq V] in
@[simp] theorem headProjection_join (e : H ⊕ I ≃ V) (h : Cube H) (x : Cube I) :
    headProjection e (joinCube e h x) = h := by
  funext i
  simp [headProjection,joinCube]

omit [Fintype H] [Fintype I] [Fintype V] [DecidableEq H] [DecidableEq I] [DecidableEq V] in
@[simp] theorem embedTailConjunction_holds (e : H ⊕ I ≃ V) (c : Conjunction I) (z : Cube V) :
    (embedTailConjunction e c).holds z ↔ c.holds (tailProjection e z) := by
  have hv (i : I) : (embedTailConjunction e c).value (e (.inr i)) = c.value i := by
    simp [embedTailConjunction]
  constructor
  · intro h i hi
    have ht := h (tailEmbedding e i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
    change z (e (.inr i)) = (embedTailConjunction e c).value (e (.inr i)) at ht
    rwa [hv] at ht
  · intro h v hmem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hmem
    change z (e (.inr i)) = (embedTailConjunction e c).value (e (.inr i))
    rw [hv]
    exact h i hi

omit [Fintype H] [Fintype I] [Fintype V] [DecidableEq H] [DecidableEq I] [DecidableEq V] in
@[simp] theorem embedTailConjunction_card (e : H ⊕ I ≃ V) (c : Conjunction I) :
    (embedTailConjunction e c).support.card = c.support.card := Finset.card_map _

theorem average_tailProjection (e : H ⊕ I ≃ V) (f : Cube I → ℝ) :
    average (fun z => f (tailProjection e z)) = average f := by
  let j := joinCubeEquiv e
  rw [← average_equiv j, average_prod]
  have he (p : Cube H × Cube I) : j p = joinCube e p.1 p.2 := rfl
  simp only [he, tailProjection_join, average_const]

omit [Fintype H] [Fintype I] [Fintype V] [DecidableEq H] in
@[simp] theorem clusterUnion_embedTail {N : Type*} (e : H ⊕ I ≃ V)
    (C : N → Conjunction I) (U : Finset N) :
    clusterUnion (fun i => embedTailConjunction e (C i)) U =
      (clusterUnion C U).map (tailEmbedding e) := by
  ext v
  constructor
  · intro h
    obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_map.mpr ⟨u,Finset.mem_biUnion.mpr ⟨i,hi,hu⟩,rfl⟩
  · intro h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨i,hi,hUi⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_map.mpr ⟨u,hUi,rfl⟩⟩

omit [Fintype H] [Fintype I] [Fintype V] [DecidableEq H] [DecidableEq I] [DecidableEq V] in
@[simp] theorem clusterOr_embedTail {N : Type*} (e : H ⊕ I ≃ V)
    (C : N → Conjunction I) (U : Finset N) (z : Cube V) :
    clusterOr (fun i => embedTailConjunction e (C i)) U z = clusterOr C U (tailProjection e z) := by
  unfold clusterOr indicator
  by_cases h : ∃ i ∈ U, (C i).holds (tailProjection e z) <;>
    simp only [embedTailConjunction_holds, h, if_true, if_false]

theorem average_clusterOr_embedTail {N : Type*} (e : H ⊕ I ≃ V)
    (C : N → Conjunction I) (U : Finset N) :
    average (clusterOr (fun i => embedTailConjunction e (C i)) U) = average (clusterOr C U) := by
  rw [funext (clusterOr_embedTail e C U), average_tailProjection]

@[simp] theorem centeredCluster_embedTail {N : Type*} (e : H ⊕ I ≃ V)
    (C : N → Conjunction I) (U : Finset N) (z : Cube V) :
    centeredCluster (fun i => embedTailConjunction e (C i)) U z =
      centeredCluster C U (tailProjection e z) := by
  unfold centeredCluster
  rw [clusterOr_embedTail, average_clusterOr_embedTail]

omit [Fintype H] [Fintype I] [Fintype V] [DecidableEq H] [DecidableEq I] [DecidableEq V] in
@[simp] theorem shortConjunctionPolynomial_embedTail {A : Type*} [Fintype A]
    (e : H ⊕ I ≃ V) (C : A → Conjunction I) (ℓ : ℕ) (z : Cube V) :
    shortConjunctionPolynomial (fun i => embedTailConjunction e (C i)) ℓ z =
      shortConjunctionPolynomial C ℓ (tailProjection e z) := by
  have he (i : A) : indicator (embedTailConjunction e (C i)).holds z =
      indicator (C i).holds (tailProjection e z) := by
    unfold indicator
    by_cases h : (C i).holds (tailProjection e z) <;>
      simp only [embedTailConjunction_holds, h, if_true, if_false]
  simp only [shortConjunctionPolynomial, he]

def headAssignmentConjunction (e : H ⊕ I ≃ V) (h : Cube H) : Conjunction V :=
  ⟨Finset.univ.map ⟨fun i => e (.inl i),fun _ _ h' => Sum.inl.inj (e.injective h')⟩,
    fun i => Sum.elim h (fun _ => false) (e.symm i)⟩

omit [Fintype I] [Fintype V] [DecidableEq H] [DecidableEq I] [DecidableEq V] in
@[simp] theorem headAssignmentConjunction_holds (e : H ⊕ I ≃ V) (h : Cube H) (z : Cube V) :
    (headAssignmentConjunction e h).holds z ↔ headProjection e z = h := by
  have hv (i : H) : (headAssignmentConjunction e h).value (e (.inl i)) = h i := by
    simp [headAssignmentConjunction]
  constructor
  · intro hh
    funext i
    exact (hh (e (.inl i)) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)).trans (hv i)
  · intro hh i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    change z (e (.inl j)) = (headAssignmentConjunction e h).value (e (.inl j))
    rw [hv]
    exact congrFun hh j

/-- Evaluating a lifted tail witness on the full cube multiplies its
fiber correlation by the probability of the selected head assignment. -/
theorem correlation_embeddedFiber (e : H ⊕ I ≃ V) (h : Cube H) (f : Cube V → ℝ) (v : Cube I → ℝ) :
    correlation f (fun z => indicator (headAssignmentConjunction e h).holds z * v (tailProjection e z)) =
      ((2:ℝ)^Fintype.card H)⁻¹ * correlation (fun x => f (joinCube e h x)) v := by
  let f' (z : Cube (H ⊕ I)) := f (z ∘ e.symm)
  let E := Equiv.arrowCongr e (Equiv.refl Bool)
  have he (z : Cube (H ⊕ I)) : E z = z ∘ e.symm := rfl
  have hfull : correlation f (fun z => indicator (headAssignmentConjunction e h).holds z * v (tailProjection e z)) =
      correlation f' (fibredWitness h v) := by
    unfold correlation
    rw [← average_equiv E]
    apply congrArg average
    funext z
    have hh : headProjection e (z ∘ e.symm) = fun i => z (.inl i) := by funext i; simp [headProjection]
    have ht : tailProjection e (z ∘ e.symm) = fun i => z (.inr i) := by funext i; simp [tailProjection]
    simp only [headAssignmentConjunction_holds, he, hh, ht, f', fibredWitness, indicator]
    by_cases hz : (fun i : H => z (.inl i)) = h <;> simp only [hz, if_true, if_false]
  rw [hfull,correlation_fibredWitness]
  rfl

end
end LeanPapers.LowRankCuts
