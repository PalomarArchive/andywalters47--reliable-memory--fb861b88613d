module

public import Gacs.Paper.Uniform.Price

/-! I → §9.2. Discharge the high-end bounds of all linear
comparisons by the actual serialized lengths. This includes
negative literals and arbitrary parallel repetitions. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process
open Strong (Triple)
noncomputable section
variable {α : Type} {m q : ℕ}

theorem member_size (s : Script α) {x : α} {xs : List α} (e : x ∈ xs) :
    (s.write x).length ≤ ((many s).write xs).length := by
  change _ ≤ (writeMany s xs).length
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [writeMany,List.length_cons,List.length_append]
    rcases List.mem_cons.mp e with h|h
    · subst a; omega
    have := ih h
    omega

private theorem sum_size {x y a b : ℕ} (hx : x < 2^a) (hy : y < 2^b) :
    x+y < 2^(a+b) := by
  have e : (x+1)*(y+1) ≤ 2^a * 2^b := Nat.mul_le_mul hx hy
  rw [pow_add]
  nlinarith

theorem abs_fit (a : ℤ) : a.natAbs < 2^(integer.write a).length := by
  apply literal_fit
  change (number.write a.natAbs).length ≤
    ((decide (a<0))::number.write a.natAbs).length
  simp

def mass (t : List Term) := (t.map fun v => v.1.natAbs).sum

theorem mass_size (t : List Term) : mass t < 2^(writeMany (pair integer fieldArg) t).length := by
  induction t with
  | nil => exact Nat.two_pow_pos _
  | cons a t ih =>
    change a.1.natAbs+mass t < 2^(true::
      ((integer.write a.1 ++ fieldArg.write a.2) ++ writeMany (pair integer fieldArg) t)).length
    rw [List.length_cons,List.length_append,List.length_append]
    exact (sum_size (abs_fit a.1) ih).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem magnitude (a : ℤ) (v : ℕ) : (split a v).1 + (split a v).2 = a.natAbs*v := by
  unfold split halves; split <;> simp

theorem totals_le (F : Params) (r : Triple q) (t : List Term) :
    (totals F r t).1+(totals F r t).2 ≤ mass t * 2^q := by
  induction t with
  | nil => simp [totals,mass]
  | cons a t ih =>
    have l : asNat (source r (operand F a.2)) < 2^q := by
      apply word_fits
      simp only [source,bits,List.length_take,List.length_drop,List.length_ofFn]; omega
    have e := Nat.mul_le_mul_left a.1.natAbs l.le
    rw [← magnitude] at e
    rw [show mass (a::t) = a.1.natAbs+mass t by rfl,add_mul]
    simp only [totals,total,product]
    omega

theorem guard_fit (F : Params) (r : Triple q) (a : Inequality) (h : (inequality.write a).length+q ≤ m) :
    (bound a F r).1 < 2^m ∧ (bound a F r).2 < 2^m := by
  have u := sum_size (mass_size a.1) (abs_fit a.2)
  have l : mass a.1 + a.2.natAbs < 2^(inequality.write a).length := by
    change _ < 2^(writeMany (pair integer fieldArg) a.1 ++ integer.write a.2).length
    rw [List.length_append]
    exact u
  have b := Nat.mul_lt_mul_of_pos_right l (Nat.two_pow_pos q)
  rw [← pow_add,add_mul] at b
  have j := b.trans_le (Nat.pow_le_pow_right (by decide) h)
  have v := totals_le F r a.1
  have w := magnitude a.2 1
  have d := Nat.le_mul_of_pos_right a.2.natAbs (Nat.two_pow_pos q)
  simp only [bound]
  omega

theorem guard_in_program {P : Rules} {I : Instruction} {a : Inequality}
    (i : I ∈ P) (g : a ∈ I.tests) :
    (inequality.write a).length ≤ (rules.write P).length := by
  have u := member_size inequality g
  have v := member_size instruction i
  apply le_trans _ v
  change _ ≤ ((many inequality).write I.tests ++ _).length
  rw [List.length_append]
  omega

end
end Gacs.Paper.Uniform.Reader
