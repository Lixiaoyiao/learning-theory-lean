import LeanPapers.DirectSums.Risk.NatarajanTraceBound

/-! At a fixed finite pool and finite menu, finitely many actual concepts
preserve all hit patterns without increasing Natarajan dimension. -/

open Set
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- A local finite experiment can preserve all comparator scores on the
menu, while encoding actual labels injectively and preserving the ambient
Natarajan upper bound. -/
theorem exists_finite_menu_restriction {X Y A : Type*} [Fintype A]
    {H : Set (X → Y)} (hH : H.Nonempty) {m v : ℕ} (hN : natarajanAtMost H v)
    (default : Y) (x : Fin m → X) (labels : Fin m → A → Y) :
    ∃ (U : Finset X) (W : Finset Y) (pool : Fin m → ↥U) (menu : Fin m → A → ↥W)
      (K : Set (↥U → ↥W)),
      default ∈ W ∧ (∀ i, (pool i).val = x i) ∧ (∀ i a, (menu i a).val = labels i a) ∧
      K.Nonempty ∧ natarajanAtMost K v ∧
      (∀ f ∈ H, ∃ g ∈ K, ∀ i a, g (pool i) = menu i a ↔ f (x i) = labels i a) ∧
      ∀ g ∈ K, ∃ f ∈ H, ∀ u, (g u).val = f u.val := by
  let incidence (f : X → Y) (p : Fin m × A) := decide (f (x p.1) = labels p.1 p.2)
  let patterns := incidence '' H
  letI : Fintype ↥patterns := Fintype.ofFinite _
  have hRep (p : ↥patterns) : ∃ f ∈ H, incidence f = p.val := p.property
  choose rep hRepH hRepEq using hRep
  let F := Finset.univ.image rep
  have hFH (f : ↥F) : f.val ∈ H := by
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp f.property
    exact hp ▸ hRepH p
  let U := (Finset.univ : Finset (Fin m)).image x
  let pool (i : Fin m) : ↥U := ⟨x i,Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  let Fvals := (Finset.univ : Finset (↥F × ↥U)).image (fun p => p.1.val p.2.val)
  let Lvals := (Finset.univ : Finset (Fin m × A)).image (fun p => labels p.1 p.2)
  let W := insert default (Fvals ∪ Lvals)
  let menu (i : Fin m) (a : A) : ↥W := ⟨labels i a,
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i,a))))⟩
  let restriction (f : ↥F) (u : ↥U) : ↥W := ⟨f.val u.val,
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (f,u))))⟩
  let K := Set.range restriction
  have hLift (g : ↥U → ↥W) (hg : g ∈ K) : ∃ f ∈ H, ∀ u, (g u).val = f u.val := by
    obtain ⟨f,rfl⟩ := hg
    exact ⟨f.val,hFH f,fun _ => rfl⟩
  have hKN : natarajanAtMost K v := by
    intro k xs hSh
    apply hN k (Subtype.val ∘ xs)
    obtain ⟨ys,hDiff,hReal⟩ := hSh
    refine ⟨fun i b => (ys i b).val,(fun i => Subtype.val_injective.ne (hDiff i)),fun b => ?_⟩
    obtain ⟨g,hg,hgFit⟩ := hReal b
    obtain ⟨f,hf,hfFit⟩ := hLift g hg
    exact ⟨f,hf,fun i => (hfFit (xs i)).symm.trans (congrArg Subtype.val (hgFit i))⟩
  let hP (f : X → Y) (hf : f ∈ H) : ↥patterns := ⟨incidence f,⟨f,hf,rfl⟩⟩
  let hF (p : ↥patterns) : ↥F := ⟨rep p,Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
  refine ⟨U,W,pool,menu,K,Finset.mem_insert_self _ _,fun _ => rfl,fun _ _ => rfl,?_,hKN,?_,hLift⟩
  · obtain ⟨f,hf⟩ := hH
    exact ⟨restriction (hF (hP f hf)),Set.mem_range_self _⟩
  · intro f hf
    let p := hP f hf
    refine ⟨restriction (hF p),Set.mem_range_self _,fun i a => ?_⟩
    have he := congrFun (hRepEq p) (i,a)
    change decide (rep p (x i) = labels i a) = decide (f (x i) = labels i a) at he
    have hEq : rep p (x i) = labels i a ↔ f (x i) = labels i a := by
      simpa only [decide_eq_decide] using he
    exact (Subtype.ext_iff : restriction (hF p) (pool i) = menu i a ↔
      rep p (x i) = labels i a).trans hEq

end LeanPapers.DirectSums.Risk
