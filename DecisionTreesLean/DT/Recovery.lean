import DT.Decode

/-! Lemma 12. The set used to refute all failed predicates is a single
union chosen after the seed. No compatibility between independently chosen
solutions of the small local tests is assumed. -/
namespace DT.Scheme
open Finset
open scoped Classical
variable {p : Sizes} (d : Scheme p)

def SeedProperty (b : Bounds) :=
  ∀ (a : Finset p.Obj) (l : p.Obj → Finset p.Word), p.objects - a.card ≤ b.loss →
    (∀ x ∈ a, (l x).card < b.H) → (∀ x ∈ a, ∀ w ∈ l x, d.valid x w) →
    ∃ s, d.GoodSeed b a s l

/-- Simultaneous refutation, including the case of an empty seed or an
empty family of consistent candidate assignments. -/
theorem simultaneous {b : Bounds} {a s : Finset p.Obj} {l}
    (seed : d.GoodSeed b a s l)
    (dec : d.Decoder a s l b)
    (budget : b.cap + b.K*b.batch ≤ b.window)
    (fit : ∀ j ⊆ a, j.card ≤ b.window → ∃ v, d.Fits j l v) :
    ∃ μ ∈ d.answers s l, d.Solves (dec.candidate μ) := by
  classical
  by_contra bad
  let A := d.answers s l
  have select (μ : p.Row) : ∃ z : Finset p.Obj, z ⊆ a ∧ z.card ≤ b.batch ∧
      (μ ∈ A → ∃ c, z = dec.support c ∧ ¬ d.test c (dec.candidate μ)) := by
    by_cases h : μ ∈ A
    · have hf : ¬∀ c, d.test c (dec.candidate μ) := fun ht => bad ⟨μ,h,ht⟩
      obtain ⟨c,hc⟩ := not_forall.mp hf
      exact ⟨_,dec.available c,dec.bound c,fun _ => ⟨c,rfl,hc⟩⟩
    · exact ⟨∅,empty_subset _,by simp,fun h' => (h h').elim⟩
  choose z hz using select
  let joint := s ∪ A.biUnion z
  have sub : joint ⊆ a := union_subset seed.1 (biUnion_subset.mpr fun μ _ => (hz μ).1)
  have sz : joint.card ≤ b.window := by
    have hzcard : (A.biUnion z).card ≤ A.card * b.batch := by
      apply card_biUnion_le.trans
      simpa only [nsmul_eq_mul, Nat.cast_id] using
        sum_le_card_nsmul A (fun μ => (z μ).card) b.batch (fun μ _ => (hz μ).2.1)
    exact (card_union_le ..).trans ((Nat.add_le_add seed.2.1
      (hzcard.trans (Nat.mul_le_mul_right _ seed.2.2.1.le))).trans budget)
  obtain ⟨v,hv⟩ := fit joint sub sz
  have hμ : d.canon s v.row ∈ A := d.answer_of_fit hv subset_union_left
  obtain ⟨c,hc,fail⟩ := (hz _).2.2 hμ
  apply fail
  apply dec.sound c joint v hv subset_union_left
  rw [← hc]
  exact (subset_biUnion_of_mem z hμ).trans subset_union_right

/-- Finite Lemma 12. The seed assumption is proved separately in Lemma 10. -/
theorem lemma12 {b : Bounds} (res : d.Resources b) (seeds : d.SeedProperty b)
    (m : Finset p.Marker) (small : m.card ≤ 5*p.P*b.j) (cover : Covers d.hit m) :
    ∃ (a s : Finset p.Obj) (dec : d.Decoder a s (d.menu m) b),
      d.GoodSeed b a s (d.menu m) ∧
      ∃ μ ∈ d.answers s (d.menu m), d.Solves (dec.candidate μ) := by
  obtain ⟨a, loss, short, fit⟩ := d.prepare res.smallLists res.connect m small cover
  obtain ⟨s, good⟩ := seeds a _ loss short fun _ _ _ hw => (mem_filter.mp hw).2.1
  obtain ⟨dec⟩ := d.make_decoder res good
  exact ⟨a,s,dec,good,d.simultaneous good dec res.budget fit⟩

end DT.Scheme
