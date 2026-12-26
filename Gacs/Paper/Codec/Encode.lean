module

public import Gacs.Paper.Codec.Inverse
public import Gacs.Paper.Codec.Lagrange

/-! Executable §19.1 systematic parity. Per information symbol the operation is a binary field product, followed by the fixed parity reduction across addresses. -/

@[expose] public section

namespace Gacs.Paper.RS.Wire
open Gacs.Strong (Word)
open Polynomial
variable {d : ℕ}

variable {n t : ℕ}

def point (d i : ℕ) : Row d := fun j => (i+1).testBit j.val

def product {n : ℕ} (f : Fin n → Row d) :=
  (List.finRange n).foldr (fun i v => mul (f i) v) (mark d 0)

/-- Index j of the 2t parity symbols. Excluding the j-th
factor implements the dual polynomial for that parity column. -/
def coeff (n : ℕ) (j : Fin (2*t)) (x : Row d) :=
  mul x (product fun k => if k = j then mark d 0 else plus x (point d (n+k.val)))

def checks (t : ℕ) (w : Fin n → Row d) : Fin (2*t) → Row d :=
  table fun j =>
    let sum := cache (total fun i : Fin n => mul (w i) (coeff n j (point d i.val)))
    mul sum (reciprocal (coeff n j (point d (n+j.val))))

def encode (t : ℕ) (w : Fin n → Row d) : Fin (n+2*t) → Row d := Fin.append w (checks t w)

noncomputable section

theorem value_product (f : Fin n → Row d) :
    value (product f) = ∏ i, value (f i) := by
  induction n with
  | zero => simp [product,one]
  | succ n ih =>
    rw [Fin.prod_univ_succ,← ih (fun i => f i.succ)]
    simp only [product,List.finRange_succ,List.foldr_cons,List.foldr_map,value_mul]

variable (room : n+2*t+1 ≤ 2^width d)
include room

theorem value_coeff (j : Fin (2*t)) (x : Row d) :
    value (coeff n j x) = pickCheck (binaryPoints d room) j (value x) := by
  rw [coeff,value_mul,value_product,pickCheck]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),ite_eq_left rfl,one,one_mul]
  apply Finset.prod_congr rfl
  intro k z
  rw [ite_eq_right (Finset.mem_erase.mp z).1,value_plus,sub_eq_add_neg,neg]
  rfl

theorem checks_exact (w : Fin n → Row d) :
    value ∘ checks t w = parity (binaryPoints d room) (value ∘ w) := by
  funext j
  rw [Function.comp_apply,checks,table_id,parity_column,neg]
  simp only [cache_id,value_mul,value_reciprocal,value_total,value_coeff room,Function.comp_apply]
  rfl

/-- The executable output at *every* address agrees with the
systematic code consumed by Nineteen.Packet. -/
theorem encode_exact (w : Fin n → Row d) :
    encode t w = (binaryCode d room).encode w := by
  funext i
  apply injective d
  change value (encode t w i) =
    (bits d).symm ((bits d) (transmit (binaryPoints d room) (value ∘ w) i))
  rw [Equiv.symm_apply_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [encode,transmit,Fin.append_left,Fin.append_left];rfl
  rw [encode,transmit,Fin.append_right,Fin.append_right]
  exact congrFun (checks_exact room w) j

end

end Gacs.Paper.RS.Wire
