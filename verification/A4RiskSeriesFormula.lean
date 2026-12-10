import A4SectionRiskCuts
import A4LearningCutFormula

/-! First-order risk comparisons with the risk cuts read from a series of
named experiments. -/

open Fol Lattice A4SectionRisk A4LearningCuts
open scoped bSet Flypitch Classical

noncomputable section
namespace A4RiskSeries

private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

private def fromFin {α : Type*} : {k : ℕ} → (Fin k → α) → DVec α k
  | 0, _ => DVec.nil
  | _ + 1, f => DVec.cons (f 0) (fromFin fun i => f i.succ)

private theorem map_fromFin {α β : Type*} (g : α → β) :
    ∀ {k : ℕ} (f : Fin k → α), (fromFin f).map g = fromFin (g ∘ f)
  | 0, _ => rfl
  | _ + 1, f => congrArg (DVec.cons (g (f 0))) (map_fromFin g fun i => f i.succ)

private theorem fromFin_nth {α : Type*} :
    ∀ {k : ℕ} (xs : DVec α k), fromFin xs.nth' = xs
  | _, .nil => rfl
  | _, .cons x xs => congrArg (DVec.cons x) (fromFin_nth xs)

private theorem append_first {α : Type*} {n : ℕ} (env : DVec α n) :
    ∀ {k : ℕ} (xs : DVec α k) (i : Fin k),
      (xs.append env).nth' ⟨i.val, by omega⟩ = xs.nth' i
  | 0, _, i => Fin.elim0 i
  | _ + 1, .cons _ xs, i =>
    Fin.cases rfl (fun j => append_first env xs j) i

private def someFields {n : ℕ} : (k : ℕ) → F (n + k) → F n
  | 0, f => f
  | k + 1, f => someFields k (bd_ex f)

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem realize_someFields {n : ℕ} :
    ∀ (k : ℕ) (f : F (n+k)) (env : DVec (bSet B) n),
      boolean_realize_bounded_formula (S := V B) env (someFields k f) DVec.nil =
        ⨆ xs : DVec (bSet B) k, boolean_realize_bounded_formula (S := V B) (xs.append env) f DVec.nil
  | 0, f, env => by
    exact le_antisymm (le_iSup (fun xs : DVec (bSet B) 0 =>
      boolean_realize_bounded_formula (S := V B) (xs.append env) f DVec.nil) .nil)
      (iSup_le fun xs => by cases xs; exact le_rfl)
  | k+1, f, env => by
    rw [someFields,realize_someFields k]
    simp only [boolean_realize_bounded_formula_ex,V_exists]
    exact le_antisymm (iSup_le fun xs => iSup_le fun x =>
      le_iSup (fun ys : DVec (bSet B) (k+1) =>
        boolean_realize_bounded_formula (S := V B) (ys.append env) f DVec.nil) (.cons x xs))
      (iSup_le fun ys => by
        cases ys with
        | cons y ys =>
          exact le_iSup_of_le ys (le_iSup (fun x : bSet B =>
            boolean_realize_bounded_formula (S := V B) (.cons x (ys.append env)) f DVec.nil) y))

inductive Kind
  | upper
  | lower

private def Kind.formula : Kind → F 24
  | .upper => riskUpperFormula
  | .lower => riskLowerFormula

def Kind.value (k : Kind) (d : ModelRiskCutNames B) (q : bSet B) : B :=
  match k with
  | .upper => riskUpperValue d q
  | .lower => riskLowerValue d q

private def namedTuple : {n : ℕ} → DVec (bSet B) n → bSet B
  | _, .nil => ∅
  | _, .cons x xs => bSet.pair x (namedTuple xs)

private def termTuple {m : ℕ} : {n : ℕ} → DVec (T m) n → T m
  | _, .nil => ∅'
  | _, .cons x xs => pair' x (termTuple xs)

private def realizeTerm {m : ℕ} (env : DVec (bSet B) m) (t : T m) : bSet B :=
  boolean_realize_bounded_term (S := V B) env t DVec.nil

private theorem realize_termTuple {m : ℕ} (env : DVec (bSet B) m) :
    ∀ {n : ℕ} (ts : DVec (T m) n),
    realizeTerm env (termTuple ts) = namedTuple (ts.map (realizeTerm env))
  | _, .nil => rfl
  | _, .cons x xs => by
    change bSet.pair (realizeTerm env x) (realizeTerm env (termTuple xs)) =
      bSet.pair (realizeTerm env x) (namedTuple (xs.map (realizeTerm env)))
    rw [realize_termTuple env]

private theorem append_last {α : Type*} {m : ℕ} (ys : DVec α m) (i : Fin m) :
    ∀ {k : ℕ} (xs : DVec α k), (xs.append ys).nth' ⟨k + i.val, by omega⟩ = ys.nth' i
  | _, .nil => by simp [DVec.nth']
  | k+1, .cons _ xs => by
    have he : k+1+i.val = k+i.val+1 := by omega
    simp only [DVec.nth',DVec.append,he,DVec.nth]
    exact append_last ys i xs

private def fields (d : ModelRiskCutNames B) : DVec (bSet B) 23 :=
  (d.arguments ∅).trunc 23 (by decide)

private theorem fields_arguments (d : ModelRiskCutNames B) (q : bSet B) :
    (fields d).concat q = d.arguments q := rfl

private def fieldRisk (k : Kind) (xs : DVec (bSet B) 23) (q : bSet B) : B :=
  boolean_realize_bounded_formula (S := V B) (xs.concat q) k.formula DVec.nil

private theorem fieldRisk_fields (k : Kind) (d : ModelRiskCutNames B) (q : bSet B) :
    fieldRisk k (fields d) q = k.value d q := by
  rw [fieldRisk,fields_arguments]
  cases k
  · exact riskUpperFormula_realize d q
  · exact riskLowerFormula_realize d q

/-- The three free arguments are the rational threshold, the sample stage,
and a graph of the stage risk parameters. -/
def stageFormula (k : Kind) : F 3 :=
  someFields 23 (let ts : DVec (T 26) 23 := fromFin fun i => v ⟨i.val, by omega⟩
    bd_and (mem' (pair' (v 24) (termTuple ts)) (v 25))
      (PaperFormula.instantiate k.formula (ts.concat (v 23))))

def stageValue (k : Kind) (q n stages : bSet B) : B :=
  ⨆ xs : DVec (bSet B) 23, (bSet.pair n (namedTuple xs) ∈ᴮ stages) ⊓ fieldRisk k xs q

theorem stageFormula_realize (k : Kind) (q n stages : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons q (.cons n (.cons stages .nil))) (stageFormula k) .nil = stageValue k q n stages := by
  rw [stageFormula,realize_someFields,stageValue]
  apply iSup_congr
  intro xs
  let base := DVec.cons q (DVec.cons n (DVec.cons stages DVec.nil))
  let env := xs.append base
  let ts : DVec (T 26) 23 := fromFin fun i => v ⟨i.val, by omega⟩
  have hts : ts.map (realizeTerm env) = xs := by
    calc
      _ = fromFin (realizeTerm env ∘ fun (i : Fin 23) => v ⟨i.val, by omega⟩) :=
        map_fromFin _ _
      _ = fromFin xs.nth' := by
        apply congrArg fromFin
        funext i
        change env.nth i.val _ = xs.nth' i
        exact append_first base xs i
      _ = xs := fromFin_nth xs
  simp only [boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',PaperFormula.realize_instantiate]
  change (bSet.pair (realizeTerm env (v 24)) (realizeTerm env (termTuple ts)) ∈ᴮ
    realizeTerm env (v 25)) ⊓ boolean_realize_bounded_formula (S := V B)
      ((ts.concat (v 23)).map (realizeTerm env)) k.formula .nil =
      (bSet.pair n (namedTuple xs) ∈ᴮ stages) ⊓ fieldRisk k xs q
  have h0 : realizeTerm env (v 23) = q := append_last base 0 xs
  have h1 : realizeTerm env (v 24) = n := append_last base 1 xs
  have h2 : realizeTerm env (v 25) = stages := append_last base 2 xs
  rw [realize_termTuple,DVec.map_concat,hts,h0,h1,h2]
  rfl

private theorem namedTuple_nth_eq :
    ∀ {k : ℕ} (xs ys : DVec (bSet B) k) (j : Fin k),
      (namedTuple xs =ᴮ namedTuple ys) ≤ xs.nth' j =ᴮ ys.nth' j
  | 0, _xs, _ys, j => Fin.elim0 j
  | _+1, .cons x xs, .cons y ys, j => by
    have h := bSet.pair_eq_pair_iff.mp (le_rfl :
      (bSet.pair x (namedTuple xs) =ᴮ bSet.pair y (namedTuple ys)) ≤ _)
    exact Fin.cases h.1 (fun i => h.2.trans (namedTuple_nth_eq xs ys i)) j

private theorem fieldRisk_congr (k : Kind) (xs ys : DVec (bSet B) 23) (q : bSet B) :
    (namedTuple xs =ᴮ namedTuple ys) ⊓ fieldRisk k xs q ≤ fieldRisk k ys q := by
  have hArgs : (namedTuple xs =ᴮ namedTuple ys) ≤ ⨅ j : Fin 24, (V B).eq
      ((xs.concat q).nth' j) ((ys.concat q).nth' j) := by
    apply le_iInf
    intro j
    by_cases h : j.val < 23
    · change _ ≤ (xs.concat q).nth j.val j.isLt =ᴮ (ys.concat q).nth j.val j.isLt
      rw [DVec.concat_nth xs q _ _ h,DVec.concat_nth ys q _ _ h]
      exact namedTuple_nth_eq xs ys ⟨j.val,h⟩
    · have hj : j.val = 23 := by have := j.isLt; omega
      change _ ≤ (xs.concat q).nth j.val j.isLt =ᴮ (ys.concat q).nth j.val j.isLt
      simp only [hj,DVec.concat_nth_last]
      exact bSet.bv_refl
  exact (inf_le_inf_right _ hArgs).trans
    (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) _ _ k.formula .nil)

/-- Stage names can vary on Boolean pieces. A row contains all twenty-three
risk arguments other than the rational threshold itself. -/
def stageTable {I : Type} (data : ℕ → I → ModelRiskCutNames B)
    (weight : ℕ → I → B) : bSet B :=
  bSet.mk (ℕ × I) (fun p => bSet.pair (bSet.of_nat p.1) (namedTuple (fields (data p.1 p.2))))
    (fun p => weight p.1 p.2)

theorem stageValue_stageTable {I : Type} (k : Kind) (data : ℕ → I → ModelRiskCutNames B)
    (weight : ℕ → I → B) (n : ℕ) (q : bSet B) :
    stageValue k q (bSet.of_nat n) (stageTable data weight) =
      ⨆ i : I, weight n i ⊓ k.value (data n i) q := by
  unfold stageValue
  apply le_antisymm
  · apply iSup_le
    intro xs
    rw [bSet.mem_unfold,iSup_inf_eq']
    apply iSup_le
    intro p
    change (weight p.1 p.2 ⊓
      (bSet.pair (bSet.of_nat n) (namedTuple xs) =ᴮ
        bSet.pair (bSet.of_nat p.1) (namedTuple (fields (data p.1 p.2))))) ⊓ fieldRisk k xs q ≤ _
    have hp := bSet.pair_eq_pair_iff.mp (le_rfl :
      (bSet.pair (bSet.of_nat n) (namedTuple xs) =ᴮ
       bSet.pair (bSet.of_nat p.1) (namedTuple (fields (data p.1 p.2)))) ≤ _)
    rcases p with ⟨m,i⟩
    by_cases h : n = m
    · subst m
      apply le_iSup_of_le i
      rw [← fieldRisk_fields]
      apply le_inf (inf_le_left.trans inf_le_left)
      exact (inf_le_inf_right _ (inf_le_right.trans hp.2)).trans (fieldRisk_congr _ _ _ _)
    · exact (inf_le_left.trans (inf_le_right.trans (hp.1.trans_eq (bSet.of_nat_inj' h)))).trans bot_le
  · apply iSup_le
    intro i
    apply le_iSup_of_le (fields (data n i))
    rw [fieldRisk_fields,bSet.mem_unfold]
    exact le_inf (inf_le_left.trans (le_iSup_of_le (n,i) (le_inf le_rfl bSet.bv_refl))) inf_le_right

private def stagedTests : F 11 :=
  bd_and (bd_and
    (PaperFormula.instantiate (stageFormula .upper) (.cons (v 1) (.cons (v 2) (.cons (v 7) .nil))))
    (PaperFormula.instantiate (stageFormula .lower) (.cons (v 0) (.cons (v 2) (.cons (v 6) .nil)))))
    (mem' (pair' (v 2) (pair' (v 4) (pair' (v 1) (v 0)))) (v 5))

private def stagedAt : F 9 :=
  bd_ex (bd_and (mem' (v 0) (v 8)) (bd_ex (bd_and (mem' (v 0) (v 9)) stagedTests)))

private def stagedTail : F 8 :=
  bd_all (bd_imp (mem' (v 0) ω') (bd_imp (mem' (pair' (v 1) (v 0)) (v 6)) stagedAt))

/-- The original asymptotic comparison with its upper and lower cut
queries computed from the supplied stages. The arguments are the margin
table, the single-task and product stage graphs, the natural-number order,
the rational carrier and the positive rational carrier. -/
def stagedLearningFormula : F 6 :=
  bd_all (bd_imp (mem' (v 0) (v 6)) (bd_ex (bd_and (mem' (v 0) ω') stagedTail)))

private abbrev Query (B : Type) [NontrivialCompleteBooleanAlgebra B] := bSet B → bSet B → B

private def compareValue (d : ModelCutRelations B) (upper lower : Query B) : B :=
  ⨅ e : bSet B, (e ∈ᴮ d.positiveRationals) ⟹
    ⨆ m : bSet B, (m ∈ᴮ bSet.omega) ⊓
      (⨅ n : bSet B, (n ∈ᴮ bSet.omega) ⟹ ((bSet.pair m n ∈ᴮ d.order) ⟹
        ⨆ u : bSet B, (u ∈ᴮ d.rationals) ⊓ ⨆ l : bSet B, (l ∈ᴮ d.rationals) ⊓
          (upper n u ⊓ lower n l ⊓ (bSet.pair n (bSet.pair e (bSet.pair u l)) ∈ᴮ d.margin))))

theorem stagedLearningFormula_realize (d : ModelCutRelations B) (product single : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons d.margin (.cons single (.cons product (.cons d.order
        (.cons d.rationals (.cons d.positiveRationals .nil)))))) stagedLearningFormula .nil =
      compareValue d (fun n u => stageValue .upper u n product)
        (fun n l => stageValue .lower l n single) := by
  simp only [stagedLearningFormula,stagedTail,stagedAt,stagedTests,compareValue,
    boolean_realize_bounded_formula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_omega',boolean_realize_bounded_term_pair',
    PaperFormula.realize_instantiate,DVec.map,stageFormula_realize,boolean_realize_bounded_term,DVec.nth,V_forall,V_exists]

private theorem stageValue_quantile_ext (k : Kind) (n table : bSet B) :
    bSet.B_ext (fun q => stageValue k q n table) := by
  simpa only [stageFormula_realize] using
    (B_ext_left_realize_bounded_formula (β := B) (stageFormula k) (.cons n (.cons table .nil)))

private theorem stageValue_stage_ext (k : Kind) (q table : bSet B) :
    bSet.B_ext (fun n => stageValue k q n table) := by
  simpa only [stageFormula_realize] using
    (B_ext_right_realize_bounded_formula (β := B) (stageFormula k) (.cons table .nil) · · q)

private theorem compare_checked_cuts (d : ModelCutRelations B)
    (hQ : d.rationals = modelRationalNameCarrier B)
    (upper lower : Query B)
    (hUq : ∀ n, bSet.B_ext (upper n)) (hLq : ∀ n, bSet.B_ext (lower n))
    (hUn : ∀ q, bSet.B_ext (fun n => upper n q)) (hLn : ∀ q, bSet.B_ext (fun n => lower n q))
    (hu : ∀ n : ℕ, ∀ q : ℚ, upper (bSet.of_nat n) (modelRationalNameTag q) =
      (bSet.pair (bSet.of_nat n) (modelRationalNameTag q) ∈ᴮ d.upper))
    (hl : ∀ n : ℕ, ∀ q : ℚ, lower (bSet.of_nat n) (modelRationalNameTag q) =
      (bSet.pair (bSet.of_nat n) (modelRationalNameTag q) ∈ᴮ d.lower)) :
    compareValue d upper lower = learningCutValue d := by
  change compareValue d upper lower =
    compareValue d (fun n q => bSet.pair n q ∈ᴮ d.upper) (fun n q => bSet.pair n q ∈ᴮ d.lower)
  unfold compareValue
  apply iInf_congr
  intro e
  congr 1
  apply iSup_congr
  intro m
  congr 1
  let margin n u l := (bSet.pair n (bSet.pair e (bSet.pair u l)) ∈ᴮ d.margin)
  let atStage (U L : Query B) (n : bSet B) : B :=
    ⨆ u : bSet B, (u ∈ᴮ d.rationals) ⊓ ⨆ l : bSet B, (l ∈ᴮ d.rationals) ⊓
      (U n u ⊓ L n l ⊓ margin n u l)
  let inTail (U L : Query B) (n : bSet B) : B := (bSet.pair m n ∈ᴮ d.order) ⟹ atStage U L n
  have hNt (U L : Query B)
      (hUn : ∀ q, bSet.B_ext (fun n => U n q)) (hLn : ∀ q, bSet.B_ext (fun n => L n q)) :
      bSet.B_ext (inTail U L) :=
    bSet.B_ext_imp (h₁ := bSet.B_ext_pair_mem_right)
      (h₂ := bSet.B_ext_iSup (h := fun u => bSet.B_ext_inf bSet.B_ext_const
        (bSet.B_ext_iSup (h := fun l => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf
          (bSet.B_ext_inf (hUn u) (hLn l)) bSet.B_ext_pair_mem_left)))))
  change (⨅ n : bSet B, (n ∈ᴮ bSet.omega) ⟹ inTail upper lower n) =
    ⨅ n : bSet B, (n ∈ᴮ bSet.omega) ⟹
      inTail (fun n q => bSet.pair n q ∈ᴮ d.upper) (fun n q => bSet.pair n q ∈ᴮ d.lower) n
  rw [← bSet.bounded_forall (h_congr := hNt upper lower hUn hLn),
    ← bSet.bounded_forall (h_congr := hNt _ _ (fun _ => bSet.B_ext_pair_mem_left)
      (fun _ => bSet.B_ext_pair_mem_left))]
  simp only [bSet.omega_bval,bSet.omega_func,top_imp]
  apply iInf_congr
  intro j
  let n : bSet B := bSet.of_nat j.down
  unfold inTail atStage
  congr 1
  have hOuter (U L : Query B) (hEq : bSet.B_ext (U n)) :
      bSet.B_ext (fun u =>
        ⨆ l : bSet B, (l ∈ᴮ d.rationals) ⊓ (U n u ⊓ L n l ⊓ margin n u l)) :=
    bSet.B_ext_iSup (h := fun l => bSet.B_ext_inf bSet.B_ext_const
      (bSet.B_ext_inf (bSet.B_ext_inf hEq bSet.B_ext_const)
        (bSet.B_ext_pair_left (bSet.B_ext_pair_right bSet.B_ext_pair_mem_right))))
  simp only [hQ] at hOuter ⊢
  let upperMem : Query B := fun n q => bSet.pair n q ∈ᴮ d.upper
  let lowerMem : Query B := fun n q => bSet.pair n q ∈ᴮ d.lower
  rw [modelRationalNameCarrier_exists _ (hOuter upper lower (hUq n)),
    modelRationalNameCarrier_exists _ (hOuter upperMem lowerMem bSet.B_ext_pair_mem_right)]
  apply iSup_congr
  intro u
  have hInner (U L : Query B) (hL : bSet.B_ext (L n)) :
      bSet.B_ext (fun l => U n (modelRationalNameTag u) ⊓ L n l ⊓ margin n (modelRationalNameTag u) l) :=
    bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const hL)
      (bSet.B_ext_pair_right (bSet.B_ext_pair_right bSet.B_ext_pair_mem_right))
  rw [modelRationalNameCarrier_exists _ (hInner upper lower (hLq n)),
    modelRationalNameCarrier_exists _ (hInner upperMem lowerMem bSet.B_ext_pair_mem_right)]
  apply iSup_congr
  intro l
  rw [hu j.down u,hl j.down l]

theorem stagedLearningFormula_eq_learningCutFormula (d : ModelCutRelations B)
    (hQ : d.rationals = modelRationalNameCarrier B) (product single : bSet B)
    (hu : ∀ n : ℕ, ∀ q : ℚ, stageValue .upper (modelRationalNameTag q) (bSet.of_nat n) product =
      (bSet.pair (bSet.of_nat n) (modelRationalNameTag q) ∈ᴮ d.upper))
    (hl : ∀ n : ℕ, ∀ q : ℚ, stageValue .lower (modelRationalNameTag q) (bSet.of_nat n) single =
      (bSet.pair (bSet.of_nat n) (modelRationalNameTag q) ∈ᴮ d.lower)) :
    boolean_realize_bounded_formula (S := V B)
      (.cons d.margin (.cons single (.cons product (.cons d.order
        (.cons d.rationals (.cons d.positiveRationals .nil)))))) stagedLearningFormula .nil =
    boolean_realize_bounded_formula (S := V B)
      (.cons d.margin (.cons d.lower (.cons d.upper (.cons d.order
        (.cons d.rationals (.cons d.positiveRationals .nil)))))) learningCutFormula .nil := by
  rw [stagedLearningFormula_realize,learningCutFormula_realize]
  exact compare_checked_cuts d hQ _ _
    (fun n => stageValue_quantile_ext .upper n product) (fun n => stageValue_quantile_ext .lower n single)
    (fun q => stageValue_stage_ext .upper q product) (fun q => stageValue_stage_ext .lower q single) hu hl

#print axioms stageFormula_realize
#print axioms stageValue_stageTable
#print axioms stagedLearningFormula_eq_learningCutFormula
end A4RiskSeries
