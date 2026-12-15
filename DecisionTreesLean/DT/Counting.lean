import DT.Packing
import DT.Lists

/-! Count all connected tests by revealing one new object at a time.
There is no factor for a new global object ID after the initial root. -/
namespace DT.Layout
open Finset
open scoped Classical
variable {p : Sizes} {d : Scheme p}

def labelCount (d : Scheme p) := 2^32 * d.listChoices^p.positions

variable (u : Layout d)

abbrev Description (x : p.Obj) := (↥(u.adj x) → Bool) × (p.Pos → d.ListToken)

noncomputable def describeAt (x : p.Obj) (e : d.Pattern) : u.Description x :=
  (fun y => decide (y.val ∈ e.val.1), Scheme.token e x)

theorem description_size (x : p.Obj) : Fintype.card (u.Description x) ≤ labelCount d := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,
    d.choices,Fintype.card_coe,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (u.degree x))

private theorem fibre_bound {A B : Type} [DecidableEq B] [Fintype B] (s : Finset A)
    (f : A → B) {n : ℕ} (h : ∀ b, (s.filter fun a => f a = b).card ≤ n) :
    s.card ≤ Fintype.card B * n := by
  rw [← fiber_card_sum s f]
  simpa only [nsmul_eq_mul, Nat.cast_id, card_univ] using
    sum_le_card_nsmul univ _ _ (fun b _ => h b)

private theorem next_object (a : Finset d.Pattern) (x : p.Obj) (s : Finset p.Obj)
    (ne : a.Nonempty) (root : ∀ e ∈ a, x ∈ e.val.1)
    (sub : ∀ e ∈ a, s ⊆ e.val.1)
    (same : ∀ e ∈ a, ∀ f ∈ a, ∀ y ∈ s, u.describeAt y e = u.describeAt y f)
    (lt : s.card < u.T) :
    ∃ y ∉ s, ∀ e ∈ a, y ∈ e.val.1 := by
  by_cases h : s.Nonempty
  · by_contra! no
    obtain ⟨e,he⟩ := ne
    have eq := u.connected e s (sub _ he) h (by
      intro i hi j hj adj
      by_contra hn
      obtain ⟨f,hf,hj'⟩ := no j hn
      have hc := congrFun (congrArg Prod.fst (same e he f hf i hi)) ⟨j,adj⟩
      simp [describeAt,hj,hj'] at hc)
    rw [eq,u.size] at lt
    omega
  · exact ⟨x,fun h' => h ⟨x,h'⟩,root⟩

theorem prefix_bound (n : ℕ) (a : Finset d.Pattern) (x : p.Obj) (s : Finset p.Obj)
    (root : ∀ e ∈ a, x ∈ e.val.1)
    (sub : ∀ e ∈ a, s ⊆ e.val.1)
    (same : ∀ e ∈ a, ∀ f ∈ a, ∀ y ∈ s, u.describeAt y e = u.describeAt y f)
    (sz : s.card+n = u.T) :
    a.card ≤ labelCount d ^ n := by
  induction n generalizing a s with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro e he f hf
    have eq (e) (he : e ∈ a) : s = e.val.1 :=
      eq_of_subset_of_card_le (sub _ he) (by rw [u.size]; omega)
    have eqset := (eq e he).symm.trans (eq f hf)
    apply Subtype.ext
    refine Prod.ext eqset ?_
    funext y i
    by_cases hy : y ∈ s
    · have h := congrFun (congrArg Prod.snd (same _ he _ hf y hy)) i
      exact (Scheme.token_ok e y i).symm.trans ((congrArg d.unpackList h).trans
        (Scheme.token_ok f y i))
    · rw [e.property.2.2.1 y (by rwa [← eq e he]), f.property.2.2.1 y (by rwa [← eq f hf])]
  | succ n ih =>
    by_cases ne : a.Nonempty
    · obtain ⟨y,hy,hy'⟩ := u.next_object a x s ne root sub same (by omega)
      rw [pow_succ']
      apply le_trans _ (Nat.mul_le_mul_right _ (u.description_size y))
      apply fibre_bound a (u.describeAt y)
      intro desc
      apply ih _ (insert y s)
      · exact fun e he => root e (mem_filter.mp he).1
      · exact fun e he => insert_subset (hy' e (mem_filter.mp he).1) (sub _ (mem_filter.mp he).1)
      · intro e he f hf z hz
        obtain ⟨ea,ed⟩ := mem_filter.mp he
        obtain ⟨fa,fd⟩ := mem_filter.mp hf
        rcases mem_insert.mp hz with rfl|h
        · exact ed.trans fd.symm
        · exact same _ ea _ fa _ h
      · rw [card_insert_of_notMem hy]; omega
    · simp [not_nonempty_iff_eq_empty.mp ne]

theorem pattern_count :
    Fintype.card d.Pattern ≤ p.objects * (labelCount d)^u.T := by
  have roots (e : d.Pattern) : ∃ x, x ∈ e.val.1 :=
    card_pos.mp (by rw [u.size]; exact u.pos)
  choose root hr using roots
  rw [← card_univ]
  apply le_trans (b := Fintype.card p.Obj * (labelCount d)^u.T) _ (by rw [Fintype.card_fin])
  apply fibre_bound _ root
  intro x
  apply u.prefix_bound _ _ x ∅
  · intro e he
    rw [← (mem_filter.mp he).2]
    exact hr e
  · exact fun _ _ => empty_subset _
  · simp
  · simp

end DT.Layout
