module

public import Gacs.Paper.S05.Irreducible
public import Gacs.Paper.S05.Correction

/-! Gács Example 5.15, pp. 48–49. Realize each field
symbol by the bits of the polynomial remainder, from
constant to highest coefficient. Use binary representations
of 1 through N for the distinct nonzero points. -/

@[expose] public section

namespace Gacs.Paper.RS
open Polynomial
open Gacs.Strong (Word)
noncomputable section

abbrev BinaryField (s : ℕ) := AdjoinRoot (modulus s)

instance (s : ℕ) : Fact (Irreducible (modulus s)) := ⟨modulus_irreducible s⟩

def bitEquiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z ≠ 0)
  left_inv := by decide
  right_inv := by decide

def width (s : ℕ) := 2 * 3^s

def bits (s : ℕ) : BinaryField s ≃ Word (width s) :=
  (AdjoinRoot.powerBasisAux' (modulus_monic s)).equivFun.toEquiv.trans
    ((finCongr (modulus_degree s)).arrowCongr bitEquiv.symm)

variable (s : ℕ)

/-- All 2^ℓ binary words of the prescribed width, and no
others, are represented by the quotient field. -/
theorem field_card : Nat.card (BinaryField s) = 2 ^ width s := by
  rw [Nat.card_congr (bits s),Nat.card_eq_fintype_card,capacity]

/-- Reading a field element represented by a polynomial
gives exactly the coefficients of its remainder modulo
x^(2·3^s)+x^(3^s)+1. -/
theorem remainder_bit (p : (ZMod 2)[X]) (i : Fin (width s)) :
    bitEquiv (bits s (AdjoinRoot.mk (modulus s) p) i) =
      (p %ₘ modulus s).coeff i.val := by
  exact bitEquiv.apply_symm_apply ((p %ₘ modulus s).coeff i.val)

/-- The field product uses ordinary binary polynomial
multiplication followed by precisely this reduction. -/
theorem product_bit (p q : (ZMod 2)[X]) (i : Fin (width s)) :
    bitEquiv (bits s (AdjoinRoot.mk (modulus s) p * AdjoinRoot.mk (modulus s) q) i) =
      (p*q %ₘ modulus s).coeff i.val := by
  rw [← map_mul,remainder_bit]

/-- The field sum uses binary coefficient addition followed
by the same reduction. -/
theorem sum_bit (p q : (ZMod 2)[X]) (i : Fin (width s)) :
    bitEquiv (bits s (AdjoinRoot.mk (modulus s) p + AdjoinRoot.mk (modulus s) q) i) =
      ((p+q) %ₘ modulus s).coeff i.val := by
  rw [← map_add,remainder_bit]

/-- The zero element has the all-zero representation. -/
theorem zero_bits : bits s 0 = binary (width s) 0 := by
  funext i
  apply bitEquiv.injective
  have h := remainder_bit s 0 i
  rw [map_zero] at h
  rw [zero_modByMonic,coeff_zero] at h
  rw [h,binary,Nat.zero_testBit]
  rfl

variable {N : ℕ}

def binaryPoints (h : N+1 ≤ 2 ^ width s) : Points (BinaryField s) N where
  α i := (bits s).symm (binary (width s) i.succ.val)
  distinct := by
    intro i j e
    exact Fin.succ_injective N (binary_inj h ((bits s).symm.injective e))
  nonzero := by
    intro i e
    have b := congrArg (bits s) e
    rw [Equiv.apply_symm_apply,zero_bits] at b
    exact Fin.succ_ne_zero i (binary_inj h b)

end
end Gacs.Paper.RS
