import Juntas.Influence
import Juntas.Padding

/-! Recovering the exact relevant set from a sufficiently accurate
randomized evaluator. No calls to the target oracle are used. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (ν : Law Ω)

def mismatch (a b : Bool) : ℝ := if a = b then 0 else 1
def edgePoint (h : Cube ι → Ω → Bool) (i : ι) (z : Cube ι × Ω × Ω) :=
  mismatch (h z.1 z.2.1) (h (flipBit i z.1) z.2.2)
def probesLaw (ι : Type) [Fintype ι] [DecidableEq ι] :=
  (Law.uniform (Cube ι)).prodLaw (ν.prodLaw ν)

theorem prediction_shift (f : Cube ι → Bool) (h : Cube ι → Ω → Bool) (i : ι) :
    |(probesLaw ν ι).mean (edgePoint h i) - influence f i| ≤ 2*risk (labeled f) ν h := by
  let D := probesLaw ν ι
  let G := fun z : Cube ι × Ω × Ω => mismatch (f z.1) (f (flipBit i z.1))
  let A := fun z : Cube ι × Ω × Ω => mismatch (h z.1 z.2.1) (f z.1)
  let B := fun z : Cube ι × Ω × Ω => mismatch (h (flipBit i z.1) z.2.2) (f (flipBit i z.1))
  have hg : D.mean G = influence f i := by
    simp only [D,G,probesLaw,Law.mean_prodLaw,Law.mean_const,Law.mean_uniform]
    apply congrArg avg
    funext x
    by_cases hx : f x = f (flipBit i x) <;> simp [mismatch,hx]
  have ha : D.mean A = risk (labeled f) ν h := by
    simp only [risk,labeled,D,A,probesLaw,Law.mean_prodLaw,Law.mean_const,Law.mean_map]
    rfl
  have hb : D.mean B = risk (labeled f) ν h := by
    simp only [risk,labeled,D,B,probesLaw,Law.mean_prodLaw,Law.mean_const,Law.mean_map,
      Law.mean_uniform]
    exact avg_equiv (shift_involutive (unitBit i)).toPerm _ _ (fun _ => rfl)
  rw [← hg,two_mul,← ha]
  conv_rhs => rhs; rw [ha,← hb]
  rw [← Law.mean_sub,← Law.mean_add]
  apply le_trans (D.abs_mean _)
  apply D.mean_mono
  intro z
  simp only [G,A,B,edgePoint,mismatch]
  cases h z.1 z.2.1 <;> cases h (flipBit i z.1) z.2.2 <;>
    cases f z.1 <;> cases f (flipBit i z.1) <;> norm_num

variable {m r : ℕ}
def readPredictor (h : Cube ι → Ω → Bool) (r : ℕ)
    (xs : Fin m → Cube ι × Ω × Ω) :=
  univ.filter fun i => 1/2^r < empirical (edgePoint h i) xs

theorem read_correct {f : Cube ι → Bool} {h : Cube ι → Ω → Bool} (hf : IsJunta f r)
    (hh : risk (labeled f) ν h ≤ 1 / 2^(r+4))
    {xs : Fin m → Cube ι × Ω × Ω}
    (ht : ∀ i, |empirical (edgePoint h i) xs - (probesLaw ν ι).mean (edgePoint h i)|
      ≤ 1/2^(r+2)) : readPredictor h r xs = actualSupport f := by
  ext i
  rw [readPredictor,actualSupport,mem_filter,mem_filter]
  refine and_congr_right fun _ => ?_
  have he := abs_le.mp (prediction_shift ν f h i)
  have hm := abs_le.mp (ht i)
  have h₁ : (1:ℝ)/2^(r+4) = (1/2^r)/16 := by rw [pow_add,← div_div]; norm_num
  have h₂ : (1:ℝ)/2^(r+2) = (1/2^r)/4 := by rw [pow_add,← div_div]; norm_num
  have hp : (0:ℝ) < 1/2^r := by positivity
  constructor
  · intro h'
    by_contra hn
    linarith [(influence_zero_iff f i).mpr hn]
  intro h'
  have hl := influence_lb hf h'
  rw [show (2:ℝ)/2^r = 2*(1/2^r) by ring] at hl
  linarith

theorem read_guarantee {f : Cube ι → Bool} {h : Cube ι → Ω → Bool} (hf : IsJunta f r)
    (hh : risk (labeled f) ν h ≤ 1/2^(r+4))
    (hm : 0 < m)
    (hb : log (200*Fintype.card ι) ≤ (m:ℝ) / 2^(2*r+3)) :
    1-1/100 ≤ ((probesLaw ν ι).iid m).prob (fun xs =>
      readPredictor h r xs = actualSupport f) := by
  have he (i) (z) : |edgePoint h i z - 1/2| ≤ 1/2 := by
    unfold edgePoint mismatch; split <;> norm_num
  apply Law.prob_compl_le
  have ht := (probesLaw ν ι).simultaneous he (by norm_num)
    (by positivity : (0:ℝ) < 1/2^(r+2)) hm
  refine le_trans (Law.prob_mono _ ?_) (ht.trans ?_)
  · intro xs hx
    by_contra! ha
    exact hx (read_correct ν hf hh (fun i => (ha i).le))
  by_cases hv : Fintype.card ι = 0
  · norm_num [hv]
  have hg : 200*(Fintype.card ι:ℝ) ≤ exp (m/2^(2*r+3)) :=
    (Real.log_le_iff_le_exp (by positivity)).mp hb
  have hq : -(m:ℝ)*(1/2^(r+2))^2/(2*(1/2)^2) = -(m/2^(2*r+3)) := by
    rw [pow_add,pow_add,mul_comm 2 r,pow_mul,div_pow]
    field_simp
  rw [hq,exp_neg]
  have hp := exp_pos ((m:ℝ)/2^(2*r+3))
  field_simp
  linarith


variable {H : Type} [Fintype H] (eval : H → Cube ι → Ω → Bool)

def locate (m r : ℕ) (h : H) : Law (Finset ι) :=
  ((probesLaw ν ι).iid m).map (readPredictor (eval h) r)

def recoverSupport {t : ℕ} (A : Learner (Cube ι) H t) (m r : ℕ)
    (z : Fin t → Example (Cube ι)) :=
  (A z).bind (locate ν eval m r)

theorem recoverSupport_accuracy {t : ℕ} (A : Learner (Cube ι) H t)
    {f : Cube ι → Bool} (hf : IsJunta f r)
    (hs : 2/3 ≤ success ν eval A (labeled f) (1/2^(r+4)))
    (hm : 0 < m) (hb : log (200*Fintype.card ι) ≤ (m:ℝ) / 2^(2*r+3)) :
    66/100 ≤ (((labeled f).iid t).bind (recoverSupport ν eval A m r)).prob
      (fun x => x = actualSupport f) := by
  unfold recoverSupport
  rw [← Law.bind_assoc,Law.prob_bind]
  refine le_trans (show (66:ℝ)/100 ≤ (2/3)*(1-1/100) by norm_num) ?_
  refine le_trans (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 1-1/100)) ?_
  apply Law.lower_of_good _ _ (fun _ => Law.prob_nonneg _ _)
  intro h hh
  rw [locate,Law.prob_map]
  exact read_guarantee ν hf hh hm hb

end Juntas
