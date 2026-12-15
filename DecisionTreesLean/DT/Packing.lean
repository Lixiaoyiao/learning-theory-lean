import DT.Layout

/-! Constructing actual fixed-width flag and record contents. The
neighbor codes do not contain global object numbers. -/
namespace DT
open Finset
open scoped Classical

variable {p : Sizes} {d : Scheme p}

namespace Scheme

abbrev ListToken (d : Scheme p) := Option (Fin d.L → Option p.Sym)

def listChoices (d : Scheme p) : ℕ := (p.alphabet+1)^d.L + 1

theorem choices (d : Scheme p) : Fintype.card d.ListToken = d.listChoices := by
  simp [ListToken,listChoices,Sizes.Sym]

noncomputable def unpackList (d : Scheme p) : d.ListToken → Finset p.Sym
  | none => univ
  | some v => univ.filter fun j => ∃ i, v i = some j

theorem pack_exists (d : Scheme p) (s : Finset p.Sym) (h : s.card ≤ d.L ∨ s = univ) :
    ∃ a, d.unpackList a = s := by
  rcases h with h|h
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (↥s) ≤ Fintype.card (Fin d.L) by
        rw [Fintype.card_coe,Fintype.card_fin]; exact h)
    let v := Function.extend e (fun j => some j.val) (fun _ => none)
    refine ⟨some v,?_⟩
    ext j
    simp only [unpackList,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi⟩
      unfold v Function.extend at hi
      split at hi
      · rename_i hx
        rw [← Option.some.inj hi]
        exact (Classical.choose hx).property
      · contradiction
    · intro hj
      exact ⟨e ⟨j,hj⟩,e.injective.extend_apply (fun z => some z.val) (fun _ => none) _⟩
  · exact ⟨none,h.symm⟩

noncomputable def token (e : d.Pattern) (x : p.Obj) (i : p.Pos) : d.ListToken :=
  if h : x ∈ e.val.1 then Classical.choose (d.pack_exists _ ((e.property.2.1 x h).1 i))
  else some (fun _ => none)

theorem token_ok (e : d.Pattern) (x : p.Obj) (i : p.Pos) :
    d.unpackList (token e x i) = e.val.2 x i := by
  by_cases h : x ∈ e.val.1
  · rw [token,dif_pos h]
    exact Classical.choose_spec (d.pack_exists _ ((e.property.2.1 x h).1 i))
  · rw [token,dif_neg h, e.property.2.2.1 x h]
    simp [unpackList]

end Scheme

namespace Layout
variable (u : Layout d)

abbrev Payload (x : p.Obj) :=
  (↥(u.adj x) → Option (Fin 3)) × Option p.Pos × Option p.Pos × d.ListToken

def recordChoices :=
  4^32 * ((p.positions+1) * ((p.positions+1) * d.listChoices))

theorem payload_size (x : p.Obj) :
    Fintype.card (u.Payload x) ≤ recordChoices (d := d) := by
  simp only [Payload, Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,
    Fintype.card_coe, Scheme.ListToken, recordChoices, Scheme.listChoices]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 4) (u.degree x))

noncomputable def payload (e : d.Pattern) (x : p.Obj) (i : p.Pos) : u.Payload x :=
  (fun y => if y.val ∈ e.val.1 then some (u.pick e y.val) else none,
    first (ordinary e x), after (ordinary e x) i, Scheme.token e x i)

/-- Membership of a neighboring copy can be decided from its two-bit slot. -/
theorem link_iff (e : d.Pattern) (x : p.Obj) (i : p.Pos) (c : p.Copy) :
    c ∈ u.links e x ↔ ∃ h : c.1 ∈ u.adj x, (u.payload e x i).1 ⟨c.1,h⟩ = some c.2 := by
  rcases c with ⟨y,j⟩
  simp only [links,mem_image,mem_inter,chosen,Prod.mk.injEq,payload]
  by_cases hy : y ∈ e.val.1 <;> simp [hy]

/-- Encode the list and pointers even for an object not in the pattern.
The separation property below is only used on active objects. -/
theorem payload_ok (e f : d.Pattern) (x : p.Obj) (i : p.Pos)
    (h : u.payload e x i = u.payload f x i) :
    u.fields e x i = u.fields f x i := by
  have eq : u.links e x = u.links f x := by
    ext c
    rw [u.link_iff e x i, u.link_iff f x i,h]
  have hh := congrArg Prod.snd h
  have h0 := congrArg Prod.fst hh
  have h1 := congrArg (fun a => a.2.1) hh
  have h2 := congrArg (fun a => d.unpackList a.2.2) hh
  unfold payload at h2
  dsimp only at h2
  rw [Scheme.token_ok e x,Scheme.token_ok f x] at h2
  exact Prod.ext eq (Prod.ext h0 (Prod.ext h1 h2))

/-- Packing premise expressed only in scalar sizes. -/
theorem records_exist (room : recordChoices (d := d) ≤ 2^(u.w-1)) : Nonempty u.Records := by
  let Z := {j : Fin u.w // j ≠ u.flag}
  have hZ : Fintype.card Z = u.w-1 := by
    have hs := Fintype.card_subtype_compl (fun j : Fin u.w => j = u.flag)
    simpa [Z,Fintype.card_subtype] using hs
  have emb (x : p.Obj) : Nonempty (u.Payload x ↪ (Z → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun,hZ,Fintype.card_bool]
    exact (u.payload_size _).trans room
  let table := fun x => Classical.choice (emb x)
  let code := fun (e : d.Pattern) (x : p.Obj) (i : p.Pos) (j : Fin u.w) =>
    if h : j ≠ u.flag then table x (u.payload e x i) ⟨j,h⟩ else true
  refine ⟨⟨code,by intros; simp [code],?_⟩⟩
  intro e f x i _ _ heq
  have h : u.payload e x i = u.payload f x i := by
    apply (table x).injective
    funext z
    simpa [code,z.property] using congrFun heq z.val
  exact u.payload_ok e f x i h

end Layout
end DT
