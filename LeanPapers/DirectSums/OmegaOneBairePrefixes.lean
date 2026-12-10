import LeanPapers.DirectSums.OmegaOneSkolemClub
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.List.FinRange

/-! Baire spaces of injective enumerations of ordinal segments. -/

open Set Filter Topology
open scoped Ordinal Classical

noncomputable section
namespace LeanPapers.DirectSums.OmegaOne.Enumeration

instance (a : Ordinal.{0}) : TopologicalSpace (Below a) := ⊥
instance (a : Ordinal.{0}) : DiscreteTopology (Below a) := ⟨rfl⟩

abbrev Space (a : Ordinal.{0}) := {e : ℕ → Below a // Function.Injective e}

abbrev value {a : Ordinal.{0}} (e : Space a) (i : ℕ) : Node := (e.val i).val

private theorem closed_injective (a : Ordinal.{0}) :
    IsClosed {e : ℕ → Below a | Function.Injective e} := by
  have hEq : {e : ℕ → Below a | Function.Injective e} =
      ⋂ i : ℕ, ⋂ j : ℕ, (fun e : ℕ → Below a => (e i,e j)) ⁻¹'
        {z : Below a × Below a | z.1 = z.2 → i = j} := by
    ext e
    simp [Function.Injective]
  rw [hEq]
  exact isClosed_iInter (fun i => isClosed_iInter (fun j =>
    (isClosed_discrete _).preimage ((continuous_apply i).prodMk (continuous_apply j))))

attribute [local instance] PiNat.metricSpace

instance (a : Ordinal.{0}) : BaireSpace (Space a) := by
  letI : CompleteSpace (ℕ → Below a) := PiNat.completeSpace
  letI : MetricSpace (Space a) := inferInstanceAs (MetricSpace {e : ℕ → Below a // Function.Injective e})
  letI : CompleteSpace (Space a) := (closed_injective a).isComplete.completeSpace_coe
  infer_instance

def Good (a : Ordinal.{0}) (p : List Node) : Prop := p.Nodup ∧ ListBelow a p

theorem good_nil (a : Ordinal.{0}) : Good a [] := by simp [Good,ListBelow]

theorem good_at_Ω {a : Ordinal.{0}} {p : List Node} (hp : Good a p) : Good Ω p :=
  ⟨hp.1,fun x _ => x.property⟩

def cylinder (a : Ordinal.{0}) (p : List Node) : Set (Space a) :=
  {e | ∀ i : Fin p.length, value e i.val = p[i]}

@[simp] theorem cylinder_nil (a : Ordinal.{0}) : cylinder a [] = univ := by
  ext e
  simp [cylinder]

theorem isOpen_cylinder (a : Ordinal.{0}) (p : List Node) : IsOpen (cylinder a p) := by
  have he : cylinder a p = ⋂ i : Fin p.length,
      (fun e : Space a => e.val i.val) ⁻¹' {x : Below a | x.val = p[i]} := by
    ext e
    simp [cylinder]
  rw [he]
  exact isOpen_iInter_of_finite (fun i =>
    (isOpen_discrete _).preimage ((continuous_apply i.val).comp continuous_subtype_val))

private theorem infinite_below {a : Ordinal.{0}} (ha : ω ≤ a) : Infinite (Below a) := by
  let lift (n : ℕ) : Below a :=
    ⟨⟨(n : Ordinal.{0}),(Ordinal.natCast_lt_omega0 n).trans omega0_lt_Ω⟩,
      (Ordinal.natCast_lt_omega0 n).trans_le ha⟩
  exact Infinite.of_injective lift (fun m n h =>
    Nat.cast_injective (congrArg (fun z : Below a => z.val.val) h))

/-- Every finite list of distinct entries extends to an injective enumeration. -/
theorem cylinder_nonempty {a : Ordinal.{0}} (ha : ω ≤ a) {p : List Node} (hp : Good a p) :
    (cylinder a p).Nonempty := by
  letI := infinite_below ha
  let head (i : Fin p.length) : Below a := ⟨p[i],hp.2 _ (List.getElem_mem i.isLt)⟩
  let tail : ℕ ↪ ↥((Set.range head)ᶜ : Set (Below a)) :=
    Set.Infinite.natEmbedding (Set.range head)ᶜ (Set.finite_range head).infinite_compl
  let f (n : ℕ) : Below a :=
    if hn : n < p.length then head ⟨n,hn⟩ else (tail (n-p.length)).val
  have hf : Function.Injective f := by
    intro m n h
    by_cases hm : m < p.length <;> by_cases hn : n < p.length
    · simp only [f,dif_pos hm,dif_pos hn] at h
      exact congrArg Fin.val (hp.1.injective_get (congrArg Subtype.val h))
    · simp only [f,dif_pos hm,dif_neg hn] at h
      exact False.elim ((tail (n-p.length)).property ⟨⟨m,hm⟩,h⟩)
    · simp only [f,dif_neg hm,dif_pos hn] at h
      exact False.elim ((tail (m-p.length)).property ⟨⟨n,hn⟩,h.symm⟩)
    · simp only [f,dif_neg hm,dif_neg hn] at h
      have he := tail.injective (Subtype.ext h)
      omega
  refine ⟨⟨f,hf⟩,fun i => ?_⟩
  simp only [value,f,dif_pos i.isLt,head]

theorem cylinder_subset_of_prefix {a : Ordinal.{0}} {p q : List Node} (h : p <+: q) :
    cylinder a q ⊆ cylinder a p := by
  intro e he i
  exact (he ⟨i.val,i.isLt.trans_le h.length_le⟩).trans (h.getElem i.isLt).symm

private def initial {a : Ordinal.{0}} (e : Space a) (n : ℕ) : List Node :=
  List.ofFn (fun i : Fin n => value e i.val)

private theorem initial_good {a : Ordinal.{0}} (e : Space a) (n : ℕ) : Good a (initial e n) := by
  refine ⟨List.nodup_ofFn.mpr (fun i j h => Fin.ext (e.property (Subtype.ext h))),?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (e.val i.val).property

private theorem initial_getElem {a : Ordinal.{0}} (e : Space a) (n i : ℕ)
    (hi : i < (initial e n).length) : (initial e n)[i] = value e i := by
  unfold initial
  rw [List.getElem_ofFn]

private theorem mem_initial {a : Ordinal.{0}} (e : Space a) (n : ℕ) : e ∈ cylinder a (initial e n) := by
  intro i
  exact (initial_getElem e n i.val i.isLt).symm

/-- The finite-prefix cylinders refine every open neighborhood and every
previous prefix simultaneously. -/
theorem exists_prefix_extension_in_open {a : Ordinal.{0}} {U : Set (Space a)} (hU : IsOpen U)
    {e : Space a} (he : e ∈ U) {p : List Node} (hp : e ∈ cylinder a p) :
    ∃ q, p <+: q ∧ Good a q ∧ e ∈ cylinder a q ∧ cylinder a q ⊆ U := by
  obtain ⟨O,hO,hEq⟩ := isOpen_induced_iff.mp hU
  have he' : e.val ∈ O := by
    change e ∈ Subtype.val ⁻¹' O
    rwa [hEq]
  obtain ⟨_,⟨f,n,rfl⟩,hf,hSub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Below a)).exists_subset_of_mem_open he' hO
  let m := max n p.length
  let q := initial e m
  have hq : q.length = m := List.length_ofFn
  have hPref : p <+: q := by
    refine List.prefix_iff_getElem.mpr ⟨hq.symm ▸ le_max_right n p.length,fun i hi => ?_⟩
    change p[i] = (initial e m)[i]
    rw [initial_getElem]
    exact (hp ⟨i,hi⟩).symm
  refine ⟨q,hPref,initial_good e m,mem_initial e m,fun v hv => ?_⟩
  rw [← hEq]
  apply hSub
  intro i hi
  have hi' : i < (initial e m).length := hq.symm ▸ hi.trans_le (le_max_left n p.length)
  have hvi := hv ⟨i,hi'⟩
  change value v i = (initial e m)[i]'hi' at hvi
  rw [initial_getElem] at hvi
  exact (Subtype.ext hvi).trans (hf i hi)

/-- Surjective enumerations form a residual set when the ordinal is countable. -/
theorem surjective_mem_residual {a : Ordinal.{0}} (hω : ω ≤ a) (ha : a < Ω) :
    {e : Space a | Function.Surjective e.val} ∈ residual (Space a) := by
  letI := countableBelow ha
  let Hit (x : Below a) : Set (Space a) := {e | ∃ i : ℕ, e.val i = x}
  have hOpen (x : Below a) : IsOpen (Hit x) := by
    change IsOpen {e : Space a | ∃ i : ℕ, e.val i = x}
    rw [show {e : Space a | ∃ i : ℕ, e.val i = x} =
        ⋃ i : ℕ, (fun e : Space a => e.val i) ⁻¹' {x} from by ext; simp]
    exact isOpen_iUnion (fun i =>
      (isOpen_discrete _).preimage ((continuous_apply i).comp continuous_subtype_val))
  have hDense (x : Below a) : Dense (Hit x) := by
    apply dense_iff_inter_open.mpr
    rintro U hU ⟨e,he⟩
    obtain ⟨q,_,hq,heq,hSub⟩ := exists_prefix_extension_in_open hU he
      (show e ∈ cylinder a [] by simp)
    by_cases hx : x.val ∈ q
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
      exact ⟨e,he,⟨i.val,Subtype.ext ((heq i).trans hi)⟩⟩
    · have hq' : Good a (q ++ [x.val]) := by
        refine ⟨List.nodup_append'.mpr ⟨hq.1,by simp,?_⟩,?_⟩
        · intro y hy hz
          have he : y = x.val := List.mem_singleton.mp hz
          exact hx (he ▸ hy)
        · intro y hy
          rcases List.mem_append.mp hy with h | h
          · exact hq.2 _ h
          · exact (List.mem_singleton.mp h).symm ▸ x.property
      obtain ⟨f,hf⟩ := cylinder_nonempty hω hq'
      have hPref : q <+: q ++ [x.val] := ⟨[x.val],rfl⟩
      refine ⟨f,hSub (cylinder_subset_of_prefix hPref hf),⟨q.length,Subtype.ext ?_⟩⟩
      have hEntry := hf ⟨q.length,by simp⟩
      simpa using hEntry
  have he : {e : Space a | Function.Surjective e.val} = ⋂ x, Hit x := by
    ext e
    simp [Hit,Function.Surjective]
  rw [he]
  exact (countable_iInter_mem).mpr (fun x => residual_of_dense_open (hOpen x) (hDense x))

end LeanPapers.DirectSums.OmegaOne.Enumeration
