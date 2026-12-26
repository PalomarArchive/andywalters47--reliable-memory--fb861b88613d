module

public import Gacs.Paper.Codec.Product

/-! Pointwise inversion for §19.1. A fixed number of binary squarings and products at the selected width, with zero mapped to zero even in a singular trial. -/

@[expose] public section

namespace Gacs.Paper.RS.Wire
open Gacs.Strong (Word)
open Polynomial
variable {d : ℕ}

def cache {n : ℕ} (f : Word n) : Word n :=
  let a := Array.ofFn f
  fun i => a[i.val]'(by simp [a])

@[simp] theorem cache_id {n : ℕ} (f : Word n) : cache f = f := by
  funext i
  simp [cache]

def mul (a b : Row d) := cache (times a b)

/-- Exponent 2^k−1, using one squaring and one multiplication per step. -/
def ladder (x : Row d) : ℕ → Row d
  | 0 => mark d 0
  | k+1 =>
    let r := ladder x k
    mul (mul r r) x

def reciprocal (x : Row d) :=
  let y := ladder x (width d - 1)
  mul y y

def power (x : Row d) : ℕ → Row d
  | 0 => mark d 0
  | n+1 => mul (power x n) x

def empty (x : Row d) := (List.finRange (width d)).all fun i => !(x i)

noncomputable section

theorem injective (d : ℕ) : Function.Injective (value (d := d)) := (bits d).symm.injective

theorem value_mul (a b : Row d) : value (mul a b) = value a * value b := by
  rw [mul,cache_id,value_times]

theorem one (d : ℕ) : value (mark d 0) = 1 := by
  rw [value_mark (by have := size d; omega),pow_zero]

theorem value_power (x : Row d) (i : ℕ) : value (power x i) = value x ^ i := by
  induction i with
  | zero => rw [power,one,pow_zero]
  | succ i ih => rw [power,value_mul,ih,pow_succ]

theorem value_ladder (x : Row d) (i : ℕ) : value (ladder x i) = value x ^ (2^i-1) := by
  induction i with
  | zero => rw [ladder,one];rfl
  | succ i ih =>
    rw [ladder,value_mul,value_mul,ih,← pow_add,← pow_succ]
    have h := Nat.one_le_pow i 2 (by decide)
    rw [pow_succ 2 i]
    congr 1
    omega

theorem value_reciprocal (x : Row d) : value (reciprocal x) = (value x)⁻¹ := by
  let : Fintype (BinaryField d) := Fintype.ofEquiv _ (bits d).symm
  have e : Fintype.card (BinaryField d) = 2^width d := by
    rw [← Nat.card_eq_fintype_card,field_card]
  have w := size d
  have l : 2 ≤ 2^(width d - 1) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ width d - 1 by omega)
  rw [reciprocal,value_mul,value_ladder,← pow_add]
  by_cases z : value x = 0
  · rw [z,inv_zero,zero_pow (by omega)]
  symm
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_succ]
  have exp : 2^(width d-1)-1+(2^(width d-1)-1)+1 = Fintype.card (BinaryField d)-1 := by
    rw [e]
    have a : 2^width d = 2^(width d-1)*2 := by
      rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  rw [exp,FiniteField.pow_card_sub_one_eq_one _ z]

theorem empty_iff (x : Row d) : empty x = true ↔ value x = 0 := by
  rw [← value_blank d, (injective d).eq_iff, funext_iff]
  simp [empty,blank]

end

end Gacs.Paper.RS.Wire
