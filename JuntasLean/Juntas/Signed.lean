import Juntas.Statistics
import Juntas.Channel

/-! Signed postprocessing. A random sign acts on the *final decision*
only. The absolute mass, not the largest individual coefficient, is
the price paid by the reduction. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

def absMass {X : Type} [Fintype X] (k : X → ℝ) := ∑ x, |k x|

structure Signed {X : Type} [Fintype X] (op : X → X → X) (μ ν : Law X) where
  k : X → ℝ
  total : ∑ x, k x = 1
  correct : ∀ y, ∑ x, μ.w x * k (op x y) = ν.w y
  left : ∀ x, Function.Involutive (op x)
  right : ∀ y, Function.Involutive (fun x => op x y)

namespace Signed
variable {X : Type} [Fintype X] {op : X → X → X} {μ ν : Law X} (S : Signed op μ ν)

theorem mass_ge : 1 ≤ absMass S.k := by
  have h := abs_sum_le_sum_abs S.k univ
  rwa [S.total,abs_one] at h

theorem mass_pos : 0 < absMass S.k := zero_lt_one.trans_le S.mass_ge

def sample : Law X where
  w x := |S.k x| / absMass S.k
  nonneg x := div_nonneg (abs_nonneg _) S.mass_pos.le
  total := by rw [← sum_div]; exact div_self S.mass_pos.ne'

def adjust (g : X → ℝ) (x : X) :=
  S.sample.mean fun v => if S.k v < 0 then 1-g (op x v) else g (op x v)

theorem adjust_test {g : X → ℝ} (hg : Test g) : Test (S.adjust g) := by
  intro x
  apply Law.test_mean
  intro v
  dsimp only
  split
  · exact ⟨sub_nonneg.mpr (hg _).2,sub_le_self _ (hg _).1⟩
  exact hg _

theorem formula (g : X → ℝ) (x : X) :
    S.adjust g x = (1-1/absMass S.k)/2 + (∑ v, S.k v*g (op x v)) / absMass S.k := by
  let L := absMass S.k
  have hp : 0 < L := S.mass_pos
  have he (v : X) :
      |S.k v|/L * (if S.k v < 0 then 1-g (op x v) else g (op x v)) =
      ((|S.k v|-S.k v)/2 + S.k v*g (op x v))/L := by
    split
    · rename_i hv
      rw [abs_of_neg hv]; ring
    · rename_i hv
      rw [abs_of_nonneg (le_of_not_gt hv)]; ring
  unfold adjust Law.mean
  simp only [sample]
  change ∑ v, |S.k v|/L * _ = _
  simp_rw [he]
  rw [← sum_div,sum_add_distrib,← sum_div,sum_sub_distrib,S.total]
  unfold L absMass
  have hh := S.mass_pos
  unfold absMass at hh
  field_simp

theorem convolution (g : X → ℝ) :
    μ.mean (fun x => ∑ v, S.k v * g (op x v)) = ν.mean g := by
  have he (x) : ∑ v, S.k v * g (op x v) = ∑ y, S.k (op x y) * g y := by
    apply Fintype.sum_equiv (S.left x).toPerm
    intro v
    change S.k v * _ = S.k (op x (op x v)) * _
    rw [S.left x v]
    rfl
  simp_rw [he]
  rw [Law.mean_sum]
  apply sum_congr rfl
  intro y _
  rw [Law.mean_mul]
  exact congrArg (· * g y) (S.correct y)

theorem uniform_convolution [Nonempty X] (g : X → ℝ) :
    (Law.uniform X).mean (fun x => ∑ v, S.k v * g (op x v)) = (Law.uniform X).mean g := by
  have he (v) : (Law.uniform X).mean (fun x => g (op x v)) = (Law.uniform X).mean g := by
    rw [Law.mean_uniform,Law.mean_uniform]
    exact avg_equiv (S.right v).toPerm _ _ (fun _ => rfl)
  rw [Law.mean_sum]
  simp_rw [Law.mean_smul,he]
  rw [← sum_mul,S.total,one_mul]

theorem adjusted_mean (g : X → ℝ) :
    μ.mean (S.adjust g) = (1-1/absMass S.k)/2 + ν.mean g / absMass S.k := by
  have he : S.adjust g = _ := funext (S.formula g)
  rw [he,Law.mean_add,Law.mean_const]
  simp only [div_eq_mul_inv,Law.mean_mul,S.convolution]

theorem adjusted_uniform [Nonempty X] (g : X → ℝ) :
    (Law.uniform _).mean (S.adjust g) =
      (1-1/absMass S.k)/2 + (Law.uniform _).mean g / absMass S.k := by
  have he : S.adjust g = _ := funext (S.formula g)
  rw [he,Law.mean_add,Law.mean_const]
  simp only [div_eq_mul_inv,Law.mean_mul,S.uniform_convolution]

variable (I : Type) [Fintype I] [DecidableEq I]
def power : Signed (fun x y i => op (x i) (y i))
    (Law.piLaw fun _ : I => μ) (Law.piLaw fun _ : I => ν) where
  k z := ∏ i, S.k (z i)
  total := by rw [← Fintype.prod_sum (fun _ : I => S.k)]; simp [S.total]
  correct y := by
    simp only [Law.piLaw,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => μ.w x*S.k (op x (y i)))]
    exact prod_congr rfl fun _ _ => S.correct _
  left x y := funext fun i => S.left (x i) (y i)
  right y x := funext fun i => S.right (y i) (x i)

theorem power_mass : absMass (S.power I).k = (absMass S.k)^Fintype.card I := by
  simp only [absMass,power,Finset.abs_prod]
  rw [← Fintype.prod_sum (fun _ : I => fun x => |S.k x|),prod_const,card_univ]

end Signed
end Juntas
