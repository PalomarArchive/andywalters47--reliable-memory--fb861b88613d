module

public import Gacs.Paper.Codec.Reciprocal

/-! §19.1. The two fixed-order syndrome systems in Example 5.15 use binary rows throughout. The adjugate formula includes the zero and singular cases. -/

@[expose] public section

namespace Gacs.Paper.RS.Wire
open Gacs.Strong (Word)
open Polynomial
variable {d : ℕ}

open Matrix
variable {r n : ℕ}

abbrev Square (d n : ℕ) := Fin n → Fin n → Row d

def determinant : {n : ℕ} → Square d n → Row d
  | 0, _ => mark d 0
  | n+1, a => cache (total (fun j : Fin (n+1) =>
    mul (a 0 j) (determinant (n := n) (fun i k => a i.succ (j.succAbove k)))))

def cofactor : {n : ℕ} → Square d n → Fin n → Fin n → Row d
  | 0, _, i, _ => i.elim0
  | n+1, a, i, j => determinant (n := n) fun u v => a (j.succAbove u) (i.succAbove v)

def table {n : ℕ} (f : Fin n → Row d) : Fin n → Row d :=
  let a := Array.ofFn f
  fun i => a[i.val]'(by simp [a])

@[simp] theorem table_id (f : Fin n → Row d) : table f = f := by funext i; simp [table]

def inverse (m : Square d n) : Square d n :=
  let v := reciprocal (determinant m)
  let a := Array.ofFn fun i => table (fun j => mul v (cofactor m i j))
  fun i => a[i.val]'(by simp [a])

def applyTo (a : Square d n) (x : Fin n → Row d) :=
  table (fun i => cache (total (fun j => mul (a i j) (x j))))

noncomputable section

def matrix (a : Square d n) : Matrix (Fin n) (Fin n) (BinaryField d) :=
  Matrix.of fun i j => value (a i j)

theorem neg (x : BinaryField d) : -x = x := neg_eq_of_add_eq_zero_left (self_add x)

theorem det_value (a : Square d n) : value (determinant a) = (matrix a).det := by
  induction n with
  | zero => rw [determinant,one,det_fin_zero]
  | succ n ih =>
    rw [determinant,cache_id,value_total,det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [neg,one_pow,one_mul,value_mul,ih]
    rfl

theorem adj_value (a : Square d n) (i j : Fin n) :
    value (cofactor a i j) = (matrix a).adjugate i j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [cofactor,det_value,adjugate_fin_succ_eq_det_submatrix,neg,one_pow,one_mul]
    rfl

theorem inverse_value (a : Square d n) : matrix (inverse a) = (matrix a)⁻¹ := by
  apply Matrix.ext
  intro i j
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  change value (inverse a i j) = _
  simp [inverse,value_mul,value_reciprocal,det_value,adj_value]

theorem apply_value (a : Square d n) (x : Fin n → Row d) :
    (value ∘ applyTo a x) = matrix a *ᵥ (value ∘ x) := by
  funext i
  simp only [applyTo,table_id,Function.comp_apply,cache_id,value_total,value_mul,matrix,
    mulVec,dotProduct,of_apply]

end

end Gacs.Paper.RS.Wire
