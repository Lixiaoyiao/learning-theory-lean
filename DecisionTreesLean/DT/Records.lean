import DT.Supports
import DT.Comparison
import DT.Explore

/-! A register scan determines a unique local label. Instead of parsing
malformed records, one can enumerate the possible labels off-line. -/
namespace DT.Layout
open Finset
open scoped Classical
variable {p : Sizes} {d : Scheme p} (u : Layout d) (r : u.Records)

noncomputable def regBits (c : p.Copy) := (univ : Finset (p.Sym × p.Pos × Fin u.w)).image
  (fun z => u.register (c,z.1) z.2.1 z.2.2)

theorem regBits_card (c : p.Copy) :
    (u.regBits c).card ≤ p.positions*p.alphabet*u.w := by
  apply card_image_le.trans
  simp [Sizes.Sym,Sizes.Pos]
  exact le_of_eq (by ring)

def agrees (x : Cube u.Bit) (c : p.Copy) (e : d.Pattern) :=
  c ∈ u.members e ∧ ∀ i a, a ∉ e.val.2 c.1 i → ∀ j,
    x (u.register (c,a) i j) = r.code e c.1 i j

theorem agrees_of_term {x : Cube u.Bit} {e : d.Pattern} (hx : (u.term r e).holds x)
    {c} (hc : c ∈ u.members e) : u.agrees r x c e :=
  ⟨hc,fun i a ha j => u.read_register r hx (a := (c,a)) (i := i) ⟨hc,ha⟩ j⟩

theorem agrees_unique (hp : 0 < p.positions) (hl : 2*d.L < p.alphabet)
    {x : Cube u.Bit} {c : p.Copy} {e f : d.Pattern}
    (he : u.agrees r x c e) (hf : u.agrees r x c f) : u.label e c = u.label f c := by
  have h1 := (u.mem_members.mp he.1).1
  have h2 := (u.mem_members.mp hf.1).1
  apply u.fields_determine (ordinary_inter h1 h2 hp)
  intro i hi
  obtain ⟨ei,fi⟩ := mem_inter.mp hi
  apply r.parse e f c.1 i ei fi
  have hc : (e.val.2 c.1 i ∪ f.val.2 c.1 i).card < Fintype.card p.Sym :=
    lt_of_le_of_lt (card_union_le ..) (by
      rw [Fintype.card_fin]
      have h3 := ordinary_short e h1 ei
      have h4 := ordinary_short f h2 fi
      omega)
  obtain ⟨a,ha⟩ := exists_mem_notMem_of_card_lt_card (by rwa [card_univ] :
    (e.val.2 c.1 i ∪ f.val.2 c.1 i).card < (univ : Finset p.Sym).card)
  have na := ha.2
  rw [mem_union,not_or] at na
  funext j
  exact (he.2 i a na.1 j).symm.trans (hf.2 i a na.2 j)

noncomputable def parseTable (c : p.Copy) (y : d.Pattern → Prop) : Option p.Label :=
  if h : ∃ e, y e then some (u.label (Classical.choose h) c) else none

noncomputable def scan (c : p.Copy) (x : Cube u.Bit) := u.parseTable c (u.agrees r x c)

theorem scan_cost (c : p.Copy) : Cost (2^(p.positions*p.alphabet*u.w)) (u.scan r c) := by
  apply Cost.weaken _ (Nat.pow_le_pow_right (by decide) (u.regBits_card c))
  apply Cost.read
  intro x y h
  have eq (a : p.Sym) (i : p.Pos) (j : Fin u.w) :
      x (u.register (c,a) i j) = y (u.register (c,a) i j) :=
    h _ (mem_image.mpr ⟨(a,i,j),mem_univ _,rfl⟩)
  unfold scan
  congr 1
  funext e
  simp only [agrees,eq]

theorem scan_some {c : p.Copy} {x : Cube u.Bit} {l : p.Label} (hs : u.scan r c x = some l) :
    ∃ e, u.agrees r x c e ∧ u.label e c = l := by
  unfold scan parseTable at hs
  split at hs
  · rename_i h
    exact ⟨_,Classical.choose_spec h,Option.some.inj hs⟩
  · contradiction

theorem scan_exact (hp : 0 < p.positions) (hl : 2*d.L < p.alphabet)
    {c : p.Copy} {x : Cube u.Bit} {e : d.Pattern} (h : u.agrees r x c e) :
    u.scan r c x = some (u.label e c) := by
  have hex : ∃ f, u.agrees r x c f := ⟨e,h⟩
  unfold scan parseTable
  rw [dif_pos hex]
  exact congrArg some (u.agrees_unique r hp hl (Classical.choose_spec hex) h)

/-- Least player in the object copy outside the reported list. -/
noncomputable def champion (c : p.Copy) (l : p.Label) (i : p.Pos) : Option p.Sym :=
  let s := (l.2 i)ᶜ
  if h : s.Nonempty then
    some (Classical.choose (exists_min_image s (fun a => rank (c,a)) h))
  else none

theorem champ_spec (c : p.Copy) (l : p.Label) (i : p.Pos) {a}
    (ha : champion c l i = some a) :
    a ∉ l.2 i ∧ ∀ z, z ∉ l.2 i → rank (c,a) ≤ rank (c,z) := by
  unfold champion at ha
  dsimp only at ha
  split at ha
  · rename_i hn
    obtain rfl := Option.some.inj ha
    simpa using Classical.choose_spec (exists_min_image (l.2 i)ᶜ (fun z => rank (c,z)) hn)
  · contradiction

theorem champ_exists (c : p.Copy) (l : p.Label) (i : p.Pos) (h : l.2 i ≠ univ) :
    ∃ a, champion c l i = some a := by
  have hn : (l.2 i)ᶜ.Nonempty := by
    by_contra he
    apply h
    exact compl_injective (by rw [not_nonempty_iff_eq_empty.mp he]; simp)
  simp [champion, hn]

noncomputable def trial (c : p.Copy) (l : p.Label) (i : p.Pos) (b : p.Player) :=
  (champion c l i).bind fun a => u.versus i (c,a) b

def tests (c : p.Copy) (l : p.Label) (x : Cube u.Bit) (i : p.Pos) :=
  ∀ b ∈ u.group (u.bucket c), ∀ k z, u.trial c l i b = some (k,z) → x k = z

theorem test_cost (c : p.Copy) (l : p.Label) :
    Cost ((u.B+1)^p.positions) (fun x => decide (∀ i, u.tests c l x i)) := by
  have h (i : p.Pos) : Cost (u.B+1) (fun x => decide (u.tests c l x i)) :=
    by
      apply ((Cost.conjunction (u.group (u.bucket c)) (u.trial c l i)).weaken
        (Nat.add_le_add_right (u.capacity (u.bucket c)) 1)).congr
      intro x
      simp [tests]
  have all := Cost.all false (fun _ => u.B+1) _ h
  rw [prod_const, card_univ, Fintype.card_fin] at all
  apply (all.map fun a => decide (∀ i, a i = true)).congr
  intro x
  simp

noncomputable def inspect (c : p.Copy) : Option p.Label → Cube u.Bit → Option p.Label
  | none => fun _ => none
  | some l => fun x => if ∀ i, u.tests c l x i then some l else none

noncomputable def probe (x : Cube u.Bit) (c : p.Copy) := u.inspect c (u.scan r c x) x

def probeBudget := 2^(p.positions*p.alphabet*u.w) * (u.B+1)^p.positions

theorem probe_cost (c : p.Copy) : Cost u.probeBudget (fun x => u.probe r x c) := by
  have aux (a) : Cost ((u.B+1)^p.positions) (u.inspect c a) := by
    cases a with
    | none => exact (Cost.pure _).weaken (Nat.one_le_pow _ _ (by omega))
    | some l =>
      apply ((u.test_cost c l).map fun b => if b then some l else none).congr
      intro x
      simp [inspect]
  exact (u.scan_cost r c).seq _ aux

end DT.Layout
