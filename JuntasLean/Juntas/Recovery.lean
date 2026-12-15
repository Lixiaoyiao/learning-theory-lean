import Juntas.Protocol

/-! Section 4. The support-discovery learner. Every transcript is padded
to the same query depth; the output is an ordinary lookup table. -/
namespace Juntas

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}

def Covers (xs : Fin t → Cube ι) (S : Finset ι) : Prop :=
  ∀ z : Cube S, ∃ j, (fun i : S => xs j i) = z

def Conflict (xs : Fin t → Cube ι) (ys : Fin t → Bool) (D : Finset ι) : Prop :=
  ∃ i j, ys i ≠ ys j ∧ ∀ l ∈ D, xs i l = xs j l

def lookup (xs : Fin t → Cube ι) (ys : Fin t → Bool) (D : Finset ι) (x : Cube ι) : Bool :=
  decide (∃ i, ys i = true ∧ ∀ l ∈ D, xs i l = x l)

theorem lookup_depends (xs : Fin t → Cube ι) (ys : Fin t → Bool) (D : Finset ι) :
    Depends (lookup xs ys D) D := by
  intro x y h
  unfold lookup
  congr 1
  apply propext
  constructor
  · rintro ⟨i,hi,hm⟩
    exact ⟨i,hi,fun l hl => (hm l hl).trans (h l hl)⟩
  · rintro ⟨i,hi,hm⟩
    exact ⟨i,hi,fun l hl => (hm l hl).trans (h l hl).symm⟩

theorem lookup_eq {xs : Fin t → Cube ι} {ys : Fin t → Bool} {D S : Finset ι}
    {f : Cube ι → Bool} (hy : ∀ i, f (xs i) = ys i) (hS : Depends f S)
    (hD : D ⊆ S) (hc : Covers xs S) (hn : ¬ Conflict xs ys D) :
    lookup xs ys D = f := by
  funext x
  obtain ⟨j,hj⟩ := hc (fun l : S => x l)
  have he : ∀ i ∈ S, xs j i = x i := fun i hi => congrFun hj ⟨i,hi⟩
  have hl : ys j = f x := (hy j).symm.trans (hS _ _ he)
  unfold lookup
  cases hfx : f x with
  | false =>
    apply decide_eq_false
    rintro ⟨i,hyi,hi⟩
    apply hn
    exact ⟨i,j,by rw [hyi,hl,hfx]; decide,fun l hm => (hi l hm).trans (he l (hD hm)).symm⟩
  | true =>
    exact decide_eq_true ⟨j,hl.trans hfx,fun l hm => he l (hD hm)⟩

/-- For each label tape, a *single* plan works against every target and support
compatible with that tape. Thus the program is chosen before the target. -/
theorem discover (xs : Fin t → Cube ι) (ys : Fin t → Bool)
    (q : ℕ) (hq : Fintype.card ι ≤ 2^q) (fuel : ℕ) (D : Finset ι) :
    ∃ p : Plan ι (Cube ι → Bool) (fuel*q),
      ∀ (f : Cube ι → Bool) (S : Finset ι), (∀ i, f (xs i) = ys i) →
      Depends f S → D ⊆ S → S.card ≤ D.card + fuel →
      Covers xs S → p.run f = f := by
  classical
  induction fuel generalizing D with
  | zero =>
    refine ⟨.pure (lookup xs ys D),fun f S hy hs hd hcard hc => ?_⟩
    apply lookup_eq hy hs hd hc
    rintro ⟨i,j,hij,hm⟩
    have he := eq_of_subset_of_card_le hd (by simpa using hcard)
    exact hij ((hy i).symm.trans ((hs _ _ (by rw [← he]; exact hm)).trans (hy j)))
  | succ fuel ih =>
    by_cases hc : Conflict xs ys D
    · obtain ⟨i,j,hij,hm⟩ := hc
      by_cases hι : Nonempty ι
      · letI := hι
        obtain ⟨p,hp⟩ := bisect_plan q (univ \ D) (xs i) (xs j) (ys i)
          ((card_le_univ _).trans hq) (by simpa using hm)
        choose go hg using (fun l : ι => ih (insert l D))
        rw [Nat.succ_mul]
        refine ⟨Plan.bind go p,fun f S hy hs hd hcard hc => ?_⟩
        have hyj : f (xs j) ≠ ys i := by rw [hy j]; exact Ne.symm hij
        obtain ⟨hj,hr⟩ := hp f (hy i) hyj
        rw [Plan.run_bind]
        apply hg _ f S hy hs (insert_subset (hs.mem_of_relevant hr) hd) _ hc
        rw [card_insert_of_notMem (mem_sdiff.mp hj).2]
        omega
      · refine ⟨.pure (lookup xs ys D),fun f _ hy _ _ _ _ => ?_⟩
        have he : xs i = xs j := funext fun l => (hι ⟨l⟩).elim
        exact (hij ((hy i).symm.trans ((congrArg f he).trans (hy j)))).elim
    · exact ⟨.pure (lookup xs ys D),fun _ _ hy hs hd _ hh => lookup_eq hy hs hd hh hc⟩

def DiscoveryLearner (ι : Type) (t q : ℕ) :=
  (Fin t → Cube ι) → (Fin t → Bool) → Plan ι (Cube ι → Bool) q

theorem exists_discovery (r t : ℕ) :
    ∃ L : DiscoveryLearner ι t (r * Nat.clog 2 (Fintype.card ι)),
      ∀ (f : Cube ι → Bool) (S : Finset ι), S.card ≤ r → Depends f S →
      ∀ xs, Covers xs S → (L xs (f ∘ xs)).run f = f := by
  classical
  choose L h using (fun (xs : Fin t → Cube ι) (ys : Fin t → Bool) =>
    discover xs ys _ (Nat.le_pow_clog (by decide : 1 < 2) _) r ∅)
  exact ⟨L, fun f S hr hs xs hc => h xs (f ∘ xs) f S (fun _ => rfl) hs
    (empty_subset _) (by simpa using hr) hc⟩

end Juntas
