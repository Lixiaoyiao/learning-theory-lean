import Juntas.Circuit
import Juntas.CommonDenominator
import Juntas.FairBook

/-! From exact rational expression values to integer counts. The
stored table uses the product of the reduced denominators. No search
for a common denominator or a feasible mixture is needed. -/
open Finset
namespace Juntas.Numeric
open Formula

theorem Sized.reduced {t : ℚ} {b : ℕ} (h : Sized b t) :
    t.num.natAbs ≤ 2^b ∧ t.den ≤ 2^b := by
  obtain ⟨n,d,hd,rfl,hn,hb⟩ := h
  rw [← Rat.divInt_eq_div,Rat.num_divInt,Rat.den_divInt,if_neg hd]
  refine ⟨(Int.natAbs_ediv_le_natAbs _ _).trans ?_,(Nat.div_le_self _ _).trans hb⟩
  rw [Int.natAbs_mul,Int.natAbs_sign,if_neg hd,one_mul]
  exact hn

variable {X Y : Type} [Fintype Y]

def denom (t : Y → ℚ) := ∏ y, (t y).den

def amount (t : Y → ℚ) (D : ℕ) (y : Y) :=
  (t y).num.toNat * (D / (t y).den)

def numbers (t : Y → ℚ) :=
  let D := denom t
  (D, amount t D)

theorem positive (t : Y → ℚ) : 0 < denom t :=
  prod_pos fun _ _ => Rat.den_pos _

theorem denom_size {t : Y → ℚ} {b : ℕ} (h : ∀ y, Sized b (t y)) :
    denom t ≤ 2^(b*Fintype.card Y) := by
  refine (prod_le_prod' (s := univ) (g := fun _ : Y => 2^b)
    (fun y _ => (h y).reduced.2)).trans ?_
  rw [prod_const,card_univ,pow_mul]

noncomputable section
variable {t : Y → ℚ} {μ : Law Y}

theorem value_amount (h : ∀ y, (t y:ℝ) = μ.w y) (y : Y) :
    μ.w y = (amount t (denom t) y:ℝ) / denom t := by
  have he := μ.nonneg y
  rw [← h,Rat.cast_def] at he
  have ht : (0:ℝ) < (t y).den := by exact_mod_cast Rat.den_pos _
  have hn : 0 ≤ (t y).num := by
    rw [le_div_iff₀ ht,zero_mul] at he
    exact_mod_cast he
  have hd : (t y).den ∣ denom t := dvd_prod_of_mem _ (mem_univ y)
  have hu : (0:ℝ) < denom t := by exact_mod_cast positive _
  have hz : ((t y).num.toNat:ℝ) = (t y).num := by exact_mod_cast Int.toNat_of_nonneg hn
  have hc : ((t y).den:ℝ)*↑(denom t / (t y).den) = denom t := by
    exact_mod_cast Nat.mul_div_cancel' hd
  rw [← h,Rat.cast_def,amount,Nat.cast_mul,hz,div_eq_div_iff ht.ne' hu.ne',← hc]
  ring

theorem amount_bound (h : ∀ y, (t y:ℝ) = μ.w y) (y : Y) :
    amount t (denom t) y ≤ denom t := by
  have hs := μ.w_le_one y
  rw [value_amount h,div_le_one (by exact_mod_cast positive t)] at hs
  exact_mod_cast hs

theorem grid_denom (h : ∀ y, (t y:ℝ) = μ.w y) : Grid (denom t) μ :=
  fun y => ⟨amount t (denom t) y,value_amount h y⟩

theorem exact_table {a : X → ℚ} {b d : ℕ} (ha : ∀ x, Sized b (a x)) (e : Y → Expr X)
    (hc : ∀ y, (e y).cost ≤ d)
    (h : ∀ y, (e y).eval (fun x => (a x:ℝ)) = μ.w y) :
    let r := fun y => (e y).eval a
    (∀ y, Expr.Safe a (d*(b+1)) (e y)) ∧
    0 < (numbers r).1 ∧ (numbers r).1 ≤ 2^(d*(b+1)*Fintype.card Y) ∧
    (∀ y, (numbers r).2 y ≤ (numbers r).1) ∧
    (∀ y, μ.w y = (↑((numbers r).2 y):ℝ)/(numbers r).1) := by
  let r := fun y => (e y).eval a
  have he (y) : (r y:ℝ) = μ.w y := ((e y).cast_eval a).trans (h y)
  exact ⟨fun y => Expr.safe ha _ (hc y),positive _,
    denom_size (fun y => (Expr.sized ha (e y)).mono (Nat.mul_le_mul_right _ (hc y))),
    amount_bound he,value_amount he⟩

end
end Juntas.Numeric
