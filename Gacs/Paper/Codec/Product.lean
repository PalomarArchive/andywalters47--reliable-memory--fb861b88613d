module

public import Gacs.Paper.Codec.Polynomial

/-! The local §19.1 multiplier. Each coefficient pair feeds at most two XORs because X^(3·3^d) = 1 and X^(2·3^d) = 1 + X^(3^d). No table of field values. -/

@[expose] public section

namespace Gacs.Paper.RS.Wire
open Gacs.Strong (Word)
open Polynomial
variable {d : ℕ}

def reduce (d k : ℕ) : Row d :=
  let m := 3^d
  let e := k % (3*m)
  if e < 2*m then mark d e
  else plus (mark d (e-2*m)) (mark d (e-m))

/-- The accumulator has one XOR per output coordinate. -/
def total {n : ℕ} (f : Fin n → Row d) : Row d :=
  (List.finRange n).foldr (fun i v => plus (f i) v) (blank d)

/-- Multiply using binary masks and the reduced monomials. -/
def times (a b : Row d) : Row d :=
  total (fun i => total (fun j => mask (a i && b j) (reduce d (i.val+j.val))))

noncomputable section

theorem root_identity (d : ℕ) : Xd d ^ (2*3^d) = (1 : BinaryField d) + Xd d ^ (3^d : ℕ) := by
  have h := AdjoinRoot.mk_eq_zero.mpr (dvd_refl (modulus d))
  rw [modulus,map_add,map_add,map_pow,map_pow,map_one,AdjoinRoot.mk_X] at h
  apply add_right_cancel (b := (Xd d ^ (3^d : ℕ)+1))
  rw [show Xd d ^ (2 * 3 ^ d) + (Xd d ^ (3^d : ℕ) + 1) = 0 from h,
    add_comm (1 : BinaryField d), self_add]

theorem root_cycle (d k : ℕ) : Xd d ^ (k%(3*3^d)) = Xd d ^ k := by
  have h : orderOf (Xd d) = 3*3^d := by
    rw [Xd,root_order d (dvd_refl _),pow_succ']
  rw [← h,pow_mod_orderOf]

theorem value_reduce (d k : ℕ) : value (reduce d k) = Xd d ^ k := by
  rw [← root_cycle d k]
  let m := 3 ^ d
  let e := k%(3*m)
  have h : e < 3*m := Nat.mod_lt _ (by unfold m; positivity)
  change value (if e < 2*m then mark d e else plus (mark d (e-2*m)) (mark d (e-m))) =
    Xd d ^ e
  split
  next l => exact value_mark l
  next l =>
    have w : width d = 2*m := rfl
    rw [value_plus,value_mark (by omega),value_mark (by omega)]
    calc
      _ = Xd d^(e-2*m) * (1+Xd d^m) := by
        rw [mul_add,mul_one,← pow_add,show e-2*m+m = e-m by omega]
      _ = Xd d^e := by
        rw [show 1+Xd d^m = Xd d^(2*m) from (root_identity d).symm,← pow_add,
          show e-2*m+2*m = e by omega]

theorem value_total {n : ℕ} (f : Fin n → Row d) :
    value (total f) = ∑ i, value (f i) := by
  induction n with
  | zero => simp [total,value_blank]
  | succ n ih =>
    rw [Fin.sum_univ_succ,← ih (fun i => f i.succ)]
    simp only [total,List.finRange_succ,List.foldr_cons,List.foldr_map,value_plus]

theorem value_times (a b : Row d) : value (times a b) = value a * value b := by
  simp only [times,value_total,value_mask,value_reduce,digit_mul,evaluate a,evaluate b,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  ring

end

end Gacs.Paper.RS.Wire
