import Juntas.IndexedTransport
import Juntas.TicketLaw

/-! A finite implementation of one nine-equation batch. The two
possible label values select tables with separate deterministic
comparison bounds. Column processing uses the selected affine code. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {B C H q d D b k L : ℕ} [NeZero q] [NeZero C]
    {J α : Type} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]
    (m : Moduli B C H q)

abbrev AffineMap9 (q : ℕ) := Nine (ZMod q) → Nine (ZMod q)

structure Encoding (μ : Law (Small L)) (B H q b k d : ℕ) [NeZero q]
    (J α : Type) [Fintype J] [DecidableEq J] [Fintype α] where
  σ : Noise (Small (halfRange L k)) B
  center : ℤ
  law : σ.μ = lumpTable μ k
  translated : ∀ x, σ.digit x = x.val-center
  tables : ∀ l, FiberTable σ q H d l
  φ : Nine (ZMod q) ≃ Cube (Fin (9*b))
  e : Layout (Fin (9*b)) J (Fin (Fintype.card α - 9*b*(Fintype.card J+1))) α

include m in
omit [DecidableEq α] in
theorem encoding_exists (μ : Law (Small L)) (hμ : Grid (2^d) μ) (hb : q = 2^b)
    (hsize : 9*b*(Fintype.card J+1) ≤ Fintype.card α) (hB : 2*halfRange L k ≤ B) :
    Nonempty (Encoding μ B H q b k (d*(k+1)) J α) := by
  obtain ⟨σ,a,he,hp,ha⟩ := recenter (lumpTable μ k) hB m.bound
  have hh : Grid (2^(d*(k+1))) σ.μ := by rw [he,pow_mul]; exact lump_grid hμ k
  obtain ⟨T⟩ := tables_exist m hh (by positivity) le_rfl hp
  obtain ⟨φ⟩ := nine_bits hb
  obtain ⟨e⟩ := exists_layout hsize
  exact ⟨⟨σ,a,he,ha,T,φ,e⟩⟩

namespace Encoding
variable {μ : Law (Small L)} (A : Encoding μ B H q b k d J α)

def target := rowFn A.e A.φ (label H)
def ideal := (compressed A.tables).padded A.e A.φ ∘ rowBundle J q A.center

theorem planted (S : Finset J) (hs : S.card = k) :
    IsJunta (A.target S) (9*b*(k+1)) ∧
    ((sparse (μ.map (fun x => (x.val:ZMod q))) S).iid 9).bind A.ideal = labeled (A.target S) := by
  refine ⟨row_junta _ _ _ _ (by simp [hs]),?_⟩
  have he := shift_lump (q := q) μ A.σ A.center A.law A.translated S hs
  have hl := bundle_law _ A.center A.σ S he
  unfold ideal target
  simp only [Function.comp_def]
  rw [← Law.bind_map _ (rowBundle J q A.center) ((compressed A.tables).padded A.e A.φ),hl,padded_planted]

theorem null : (Law.uniform _).bind A.ideal = Law.uniform _ := by
  unfold ideal
  simp only [Function.comp_def]
  rw [← Law.bind_map _ (rowBundle J q A.center) ((compressed A.tables).padded A.e A.φ),Law.map_equiv_uniform,padded_null]

def adapter (pick : Bool → Law (AffineMap9 q)) (z : Fin 9 → Response J q) :=
  ((Law.uniform Bool).bind fun l => (pick l).map fun F =>
    (linRow F (rowBundle J q A.center z),l)).bind (padExample (packRows A.e A.φ))

theorem adapter_close {pick : Bool → Law (AffineMap9 q)} {ε : ℝ}
    (h : ∀ l, Close ε (pick l) (A.tables l).pick) (z : Fin 9 → Response J q) :
    Close ε (A.adapter pick z) (A.ideal z) := by
  unfold adapter ideal
  apply Close.bind
  apply Close.under
  intro l
  exact (h l).map _

structure Sampler (t : ℕ) where
  fallback : ∀ l, (A.tables l).I
  n : ∀ l, (A.tables l).I → ℕ
  nonzero : ∀ l, NeZero (A.tables l).M
  tape : ∀ l, Nat.clog 2 (A.tables l).M ≤ codeBits q d
  counts : ∀ l i, n l i ≤ (A.tables l).M
  comparisons : ∀ l k, Sampling.comparisons (n l) univ.toList k ≤ listLength q
  close : ∀ l, letI := nonzero l
    Close (1/(2:ℝ)^t) ((Law.uniform _).map
      (fun z => (frame9 q).evaluate ((frame9 q).code
        ((A.tables l).maps (Sampling.rejectTable (A.tables l).M t (fallback l) (n l) z)))))
      (A.tables l).pick

omit [DecidableEq α] in
theorem sampler_exists (t : ℕ) : Nonempty (A.Sampler t) := by
  choose x n h a b c e using (fun l => (A.tables l).samples t)
  exact ⟨⟨x,n,h,a,b,c,e⟩⟩

variable {t : ℕ}
def Sampler.draw (S : A.Sampler t) (l : Bool) : Law (AffineMap9 q) :=
  letI := S.nonzero l
  (Law.uniform _).map fun z => (frame9 q).evaluate ((frame9 q).code
    ((A.tables l).maps (Sampling.rejectTable (A.tables l).M t (S.fallback l) (S.n l) z)))

theorem sampled (S : A.Sampler t) (z : Fin 9 → Response J q) :
    Close (1/(2:ℝ)^t) (A.adapter (S.draw A) z) (A.ideal z) :=
  A.adapter_close S.close z

end Encoding
end Juntas.LWE
