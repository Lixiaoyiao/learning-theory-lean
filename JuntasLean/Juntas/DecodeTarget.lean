import Juntas.Separation
import Juntas.Padding

/-! The interleaved predicate as an actual Boolean junta. The set S is
the support of the secret rows. Any ordering and any padding are allowed. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K I N L κ α : Type} [Field K] [DecidableEq K]
  [Fintype N] [DecidableEq N] [Fintype L] [Fintype I] [DecidableEq I]

abbrev Wire (N L κ α : Type) := ((N ⊕ L) × Bits ⊕ κ) ≃ α
abbrev Input (K N L : Type) := (N → K) × (L → K)

def active (Z : N → L → K) := univ.filter (fun i => Z i ≠ 0)
omit [DecidableEq N] in
@[simp] theorem mem_active {Z : N → L → K} {i : N} :
    i ∈ active Z ↔ Z i ≠ 0 := by simp [active]

variable (c : Codec K) (w : Wire N L κ α)

def pack : Input K N L × Cube κ ≃ Cube α where
  toFun z i := match w.symm i with
    | .inl (.inl j,t) => c.bits (z.1.1 j) t
    | .inl (.inr j,t) => c.bits (z.1.2 j) t
    | .inr a => z.2 a
  invFun x := ((fun j => c.bits.symm (fun t => x (w (.inl (.inl j,t)))),
      fun j => c.bits.symm (fun t => x (w (.inl (.inr j,t))))),
    fun a => x (w (.inr a)))
  left_inv z := by ext <;> simp
  right_inv x := by
    funext a
    obtain ⟨a,rfl⟩ := w.surjective a
    rcases a with ⟨_|_,_⟩|a <;> simp

def detected (Z : N → L → K) (G : (I → K) →+ (L → K)) (z : Input K N L) :=
  member c G (z.2 + applyRows Z z.1)

def predicate (Z : N → L → K) (G : (I → K) →+ (L → K)) (x : Cube α) :=
  detected c Z G ((pack c w).symm x).1

omit [DecidableEq N] in
theorem pack_target (Z : N → L → K) (G : (I → K) →+ (L → K))
    (z : Input K N L × Cube κ) :
    predicate c w Z G (pack c w z) = detected c Z G z.1 := by simp [predicate]

variable [DecidableEq α]
def relevantWires (Z : N → L → K) : Finset α :=
  (univ.image (fun j : ↥(active Z) × Bits => w (.inl (.inl j.1.val,j.2)))) ∪
    (univ.image (fun j : L × Bits => w (.inl (.inr j.1,j.2))))

theorem target_depends (Z : N → L → K) (G : (I → K) →+ (L → K)) :
    Depends (predicate c w Z G) (relevantWires w Z) := by
  intro x y h
  let z := ((pack c w).symm x).1
  let z' := ((pack c w).symm y).1
  have hx (i) (hi : i ∈ active Z) : z.1 i = z'.1 i :=
    congrArg c.bits.symm (funext fun t => h (w (.inl (.inl i,t)))
      (mem_union_left _ (mem_image.mpr ⟨(⟨i,hi⟩,t),mem_univ _,rfl⟩)))
  have hy : z.2 = z'.2 := funext fun j => congrArg c.bits.symm (funext fun t =>
    h (w (.inl (.inr j,t))) (mem_union_right _ (mem_image.mpr ⟨(j,t),mem_univ _,rfl⟩)))
  have he : applyRows Z z.1 = applyRows Z z'.1 := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ active Z
    · rw [hx _ hi]
    have hz : Z i = 0 := not_not.mp (fun hn => hi (mem_active.mpr hn))
    rw [hz,smul_zero,smul_zero]
  change member c G (z.2 + applyRows Z z.1) = member c G (z'.2 + applyRows Z z'.1)
  rw [hy,he]

omit [DecidableEq N] in
theorem wires_bound (Z : N → L → K) :
    (relevantWires w Z).card ≤ 512*((active Z).card + Fintype.card L) := by
  unfold relevantWires
  refine le_trans (card_union_le _ _) ?_
  refine le_trans (Nat.add_le_add card_image_le card_image_le) ?_
  rw [card_univ,card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_fin]
  exact le_of_eq (by ring)

theorem target_junta (Z : N → L → K) (G : (I → K) →+ (L → K)) :
    IsJunta (predicate c w Z G) (512*((active Z).card + Fintype.card L)) :=
  ⟨_,wires_bound w Z,target_depends c w Z G⟩

theorem input_bit (Z : N → L → K) (G : (I → K) →+ (L → K)) (h : Separated c G)
    (j : N) (t : Bits) :
    Relevant (predicate c w Z G) (w (.inl (.inl j,t))) ↔ j ∈ active Z := by
  constructor
  · intro hr
    have hi := (target_depends c w Z G).mem_of_relevant hr
    rcases mem_union.mp hi with ha|ha
    · obtain ⟨⟨⟨i,hi⟩,u⟩,_,he⟩ := mem_image.mp ha
      have hh : i = j := Sum.inl.inj (congrArg Prod.fst (Sum.inl.inj (w.injective he)))
      exact hh ▸ hi
    · obtain ⟨⟨i,u⟩,_,he⟩ := mem_image.mp ha
      simp at he
  intro hj
  let a := c.bits.symm (unitBit t)
  have ha : a ≠ 0 := by
    intro he
    have hi := congrArg c.bits he
    have hh : unitBit t = zeros _ := by simpa [a,c.zero] using hi
    have := congrFun hh t
    simp [unitBit,zeros] at this
  have hn : a • Z j ≠ 0 := smul_ne_zero ha (mem_active.mp hj)
  obtain ⟨y,hy⟩ := no_period c G h hn
  let x : N → K := fun i => if i = j then a else 0
  have he : applyRows Z x = a • Z j := by simp [applyRows,x,ite_smul]
  refine ⟨pack c w ((x,y),zeros _),pack c w ((0,y),zeros _),?_,?_⟩
  · intro k hk
    obtain ⟨k,rfl⟩ := w.surjective k
    rcases k with ⟨i,u⟩|k
    · cases i with
      | inr i => simp [pack]
      | inl i =>
        by_cases hi : i = j
        · subst i
          have hu : u ≠ t := fun he => hk (by rw [he])
          simp [pack,x,a,c.zero,unitBit,zeros,hu]
        simp [pack,x,hi]
    simp [pack]
  rw [pack_target,pack_target]
  have hz : applyRows Z (0 : N → K) = 0 := by simp [applyRows]
  simp only [detected,he,hz,add_zero]
  exact hy


omit [DecidableEq N] [DecidableEq α] in
theorem output_bit (Z : N → L → K) (G : (I → K) →+ (L → K)) (h : Separated c G)
    (j : L) (t : Bits) :
    Relevant (predicate c w Z G) (w (.inl (.inr j,t))) := by
  classical
  let a := c.bits.symm (unitBit t)
  let u : L → K := fun i => if i = j then a else 0
  have ha : a ≠ 0 := by
    intro he
    have hh : unitBit t = zeros _ := by simpa [a,c.zero] using congrArg c.bits he
    have := congrFun hh t
    simp [unitBit,zeros] at this
  have hu : u ≠ 0 := fun h => ha (by simpa [u] using congrFun h j)
  obtain ⟨y,hy⟩ := no_period c G h hu
  refine ⟨pack c w ((0,y+u),zeros _),pack c w ((0,y),zeros _),?_,?_⟩
  · intro k hk
    obtain ⟨k,rfl⟩ := w.surjective k
    rcases k with ⟨i,v⟩|k
    · cases i with
      | inl i => simp [pack]
      | inr i =>
        by_cases hi : i = j
        · subst i
          have hv : v ≠ t := fun he => hk (by rw [he])
          simp [pack,u,c.add,a,shift,unitBit,hv]
        simp [pack,u,hi]
    simp [pack]
  rw [pack_target,pack_target]
  have hz : applyRows Z (0 : N → K) = 0 := by simp [applyRows]
  simp only [detected,hz,add_zero]
  exact hy

def readPositions (A : Finset α) : Finset N := univ.filter fun j =>
  w (.inl (.inl j,(0:Bits))) ∈ A

variable [Fintype α]

theorem readPositions_exact (Z : N → L → K) (G : (I → K) →+ (L → K)) (h : Separated c G) :
    readPositions w (actualSupport (predicate c w Z G)) = active Z := by
  ext j
  simp only [readPositions,actualSupport,mem_filter,mem_univ,true_and,input_bit c w Z G h]

end Juntas.Decoding
