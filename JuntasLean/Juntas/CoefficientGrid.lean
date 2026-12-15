import Juntas.Binary
import Juntas.Influence

/-! The nonzero Walsh coefficients of a Boolean junta have a
dimension-free separation determined by its *support* size. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Cube ι → Bool}

omit [DecidableEq ι] in
theorem abs_character (s x : Cube ι) : |chi s x| = 1 := by
  have h := chi_sq s x
  rcases sq_eq_one_iff.mp h with he | he <;> simp [he]

omit [DecidableEq ι] in
theorem sign_integral (f : Cube ι → Bool) (s x : Cube ι) :
    ∃ a : ℤ, signBit (f x)*chi s x = (a : ℝ) := by
  have h : (signBit (f x)*chi s x)^2 = 1 := by rw [mul_pow,chi_sq,signBit_sq,one_mul]
  rcases sq_eq_one_iff.mp h with he | he
  · exact ⟨1,by rw [he,Int.cast_one]⟩
  exact ⟨-1,by rw [he,Int.cast_neg,Int.cast_one]⟩

theorem coefficient_grid {S : Finset ι} (hf : Depends f S) (s : Cube ι) :
    ∃ a : ℤ, hat (signBit ∘ f) s = (a : ℝ) / 2^S.card := by
  by_cases h : hat (signBit ∘ f) s = 0
  · exact ⟨0,by rw [h,Int.cast_zero,zero_div]⟩
  have hs := hat_supported hf h
  let lift := fun (z : Cube S) (i : ι) => if hi : i ∈ S then z ⟨i,hi⟩ else false
  let g := fun z => signBit (f (lift z)) * chi s (lift z)
  have hg : hat (signBit ∘ f) s = avg g := by
    let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ S) (fun _ => Bool)
    rw [hat,avg_equiv e _ (fun z => g z.1) ?_,avg_prod]
    · simp only [avg_const]
    intro x
    have hx (i : ι) (hi : i ∈ S) : x i = lift (e x).1 i := by
      simp only [lift,dif_pos hi]
      rfl
    change signBit (f x)*chi s x = signBit (f (lift (e x).1))*chi s (lift (e x).1)
    rw [hf _ _ hx]
    congr 1
    apply prod_congr rfl
    intro i _
    by_cases hi : s i = true
    · rw [hx i (hs (mem_supp.mpr hi))]
    simp [hi]
  choose a ha using fun z => sign_integral f s (lift z)
  refine ⟨∑ z, a z,?_⟩
  rw [hg,avg,cube_card,Nat.cast_pow,Nat.cast_ofNat,Int.cast_sum]
  exact congrArg (fun x : ℝ => x / 2^S.card) (sum_congr rfl fun z _ => ha z)

theorem coefficient_lower {r : ℕ} (hf : IsJunta f r) {s : Cube ι}
    (hs : hat (signBit ∘ f) s ≠ 0) :
    1 / (2:ℝ)^r ≤ |hat (signBit ∘ f) s| := by
  obtain ⟨S,hr,h⟩ := hf
  obtain ⟨a,ha⟩ := coefficient_grid h s
  have hn : a ≠ 0 := by rintro rfl; simp [ha] at hs
  have hb : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast (show 1 ≤ |a| by have := abs_pos.mpr hn; omega)
  rw [ha,abs_div,abs_of_pos (show (0:ℝ) < 2^S.card by positivity)]
  exact (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hr)).trans (div_le_div_of_nonneg_right hb (by positivity))

end Juntas
