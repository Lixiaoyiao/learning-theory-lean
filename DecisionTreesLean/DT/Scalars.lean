import DT.Base

/-! Natural-number arithmetic for the concrete leaf and precision budgets. -/
namespace DT
namespace Scalar

theorem bernoulli (a m : ℕ) : m*a+1 ≤ (a+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    exact le_trans (by nlinarith [Nat.zero_le (m*a*a)] : (m+1)*a+1 ≤ (m*a+1)*(a+1))
      (Nat.mul_le_mul_right _ ih)

theorem poly (R : ℕ) (hr : 32 ≤ R) : 3*R^4 ≤ 2^R := by
  induction R, hr using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    have h1 := Nat.pow_le_pow_left (show 8*(r+1) ≤ 9*r by omega) 4
    rw [mul_pow,mul_pow] at h1
    rw [pow_succ 2 r]
    nlinarith only [h1,ih,Nat.zero_le (r^4)]

theorem price {R B w : ℕ} (hr : 32 ≤ R) (hb : B ≤ R^3) (hw : w ≤ R) :
    R*(B+w)+1 ≤ 2^R := by
  have le : B+w ≤ 2*R^3 := by
    have := Nat.le_self_pow (by decide : 3 ≠ 0) R
    omega
  have pos : 0 < R^4 := pow_pos (by omega) _
  exact le_trans (by nlinarith only [pos,Nat.mul_le_mul_left R le]) (poly R hr)

theorem precision {R B w T m l : ℕ} (hr : 32 ≤ R) (hb : B ≤ R^3) (hw : w ≤ R)
    (hl : 1 ≤ l) (ht : 1 ≤ T) (hs : T*R^16 ≤ m) :
    (T*l*R*(B+w)+3)*R^11 ≤ 4*(m*l) := by
  have h1 : B+w ≤ 2*R^3 := by
    have := Nat.le_self_pow (by decide : 3 ≠ 0) R
    omega
  have h2 : 3 ≤ T*l*R^4 := by
    have he := Nat.le_self_pow (by decide : 4 ≠ 0) R
    have hv := Nat.le_mul_of_pos_left (R^4) (Nat.mul_pos ht hl)
    omega
  calc
    _ ≤ (T*l*R*(2*R^3) + T*l*R^4)*R^11 :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2)
    _ = 3*T*l*R^15 := by ring
    _ ≤ 4*T*l*R^16 := Nat.mul_le_mul (by gcongr; omega)
      (Nat.pow_le_pow_right (by omega) (by decide))
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right l hs]

theorem last_checks {R B w T G l : ℕ} (h : R*(B+w) + 1 ≤ 2^R) :
    (T*l*R*(B+w)+1)^(G/T) ≤ 2^(G*l*R) := by
  calc
    _ = (T*l*(R*(B+w))+1)^(G/T) := by rw [mul_assoc (T*l) R]
    _ ≤ ((R*(B+w)+1)^(T*l))^(G/T) := Nat.pow_le_pow_left (bernoulli ..) _
    _ ≤ ((2^R)^(T*l))^(G/T) := Nat.pow_le_pow_left (Nat.pow_le_pow_left h _) _
    _ = 2^((G/T*T)*l*R) := by rw [← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.div_mul_le_self G T)))

theorem attempts {R B w : ℕ} (l : ℕ) (hr : 32 ≤ R) (h : R*(B+w)+1 ≤ 2^R) :
    2^(l*R*w) * (B+1)^l ≤ 2^(l*R*(w+1)) := by
  have hb : B+1 ≤ 2^R := by
    have := Nat.le_mul_of_pos_left (B+w) (show 0 < R by omega)
    omega
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb l))
  rw [← pow_mul,← pow_add]
  exact le_of_eq (by congr 1; ring)

theorem leaf_count {R B w T G m : ℕ} (l : ℕ)
    (hb : B ≤ R^3) (hw : 6*(36*(w+1)+1) ≤ R) (hg : G*R^2 ≤ 6*m) :
    2^(3*(m*l)) * (2^(l*R*w) * (B+1)^l)^(4*G+G*32) *
      (T*l*R*(B+w)+1)^(G/T) ≤ 2^(4*(m*l)) := by
  have hr : 32 ≤ R := by omega
  have h := price hr hb (show w ≤ R by omega)
  have budget : G*l*R*(36*(w+1)+1) ≤ m*l := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6)
    calc
      _ = G*l*R*(6*(36*(w+1)+1)) := by ring
      _ ≤ G*l*R*R := Nat.mul_le_mul_left _ hw
      _ = G*R^2*l := by ring
      _ ≤ _ := by rw [← mul_assoc 6]; exact Nat.mul_le_mul_right l hg
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (attempts l hr h) _)) (last_checks h))
  rw [← pow_mul, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [budget]

end Scalar
end DT
