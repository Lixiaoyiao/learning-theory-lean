import Juntas.Hypergeom

/-! Exact shell counts over the field, optionally requiring a fixed
subset of positions to be nonzero. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K N : Type} [Field K] [DecidableEq K] [Fintype N] [DecidableEq N]
    {w : ℕ}

theorem support_unpack (x : Codes N K w) : support (unpackCode x) = x.1.val := by
  ext i
  by_cases hi : i ∈ x.1.val
  · rw [support_mem,unpackCode,dif_pos hi]
    exact iff_of_true (x.2 ⟨i,hi⟩).property hi
  simp [unpackCode,hi]

theorem unpack_injective : Function.Injective (unpackCode (N := N) (K := K) (j := w)) := by
  rintro ⟨a,f⟩ ⟨b,g⟩ he
  have hab : a = b := Subtype.ext ((support_unpack ⟨a,f⟩).symm.trans
    ((congrArg support he).trans (support_unpack ⟨b,g⟩)))
  subst b
  congr 1
  funext i
  apply Subtype.ext
  simpa [unpackCode] using congrFun he i.val

abbrev RestrictedCodes (N K : Type) [Field K] [Fintype N] [DecidableEq N]
    (w : ℕ) (T : Finset N) :=
  Σ S : {S : Weight N w // T ⊆ S.val}, (↥S.val.val → {v : K // v ≠ 0})

def unpackFixed (T : Finset N) (x : RestrictedCodes N K w T) :
    {v : N → K // (support v).card = w ∧ T ⊆ support v} :=
  ⟨unpackCode ⟨x.1.val,x.2⟩,by rw [support_unpack]; exact ⟨weight_card _,x.1.property⟩⟩

theorem unpackFixed_bij (T : Finset N) :
    Function.Bijective (unpackFixed (N := N) (K := K) (w := w) T) := by
  constructor
  · rintro ⟨⟨a,ha⟩,f⟩ ⟨⟨b,hb⟩,g⟩ he
    have hh : (⟨a,f⟩ : Codes N K w) = ⟨b,g⟩ := unpack_injective (congrArg Subtype.val he)
    cases hh
    rfl
  rintro ⟨v,hv,ht⟩
  have he : ∃ x : Codes N K w, unpackCode x = v := by rw [← hv]; exact pack_code v
  obtain ⟨x,rfl⟩ := he
  rw [support_unpack] at ht
  exact ⟨⟨⟨x.1,ht⟩,x.2⟩,rfl⟩

variable [Fintype K]
theorem shell_probability (T : Finset N) (h : T.card ≤ w) :
    (Law.uniform (N → K)).prob (fun v => (support v).card = w ∧ T ⊆ support v) =
      ((Fintype.card N-T.card).choose (w-T.card):ℝ) *
         ((Fintype.card K-1:ℕ):ℝ)^w / (Fintype.card K:ℝ)^Fintype.card N := by
  rw [uniform_event,← Fintype.card_congr (Equiv.ofBijective _
    (unpackFixed_bij (K := K) (w := w) T)),Fintype.card_fun,Fintype.card_sigma]
  have h₀ : Fintype.card {v : K // v ≠ 0} = Fintype.card K - 1 := by
    rw [Fintype.card_subtype_compl (fun v : K => v = 0)]
    simp
  have he (x : {x : Weight N w // T ⊆ x.val}) :
      Fintype.card (↥x.val.val → {v : K // v ≠ 0}) = (Fintype.card K-1)^w := by
    rw [Fintype.card_fun,h₀,Fintype.card_coe,weight_card]
  simp only [he,sum_const,card_univ,smul_eq_mul,Nat.cast_pow,Nat.cast_mul]
  rw [Fintype.card_congr (removeFixed T h),Fintype.card_coe,card_powersetCard,card_compl]

end Juntas.Decoding
