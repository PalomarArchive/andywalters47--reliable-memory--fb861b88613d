module

public import Gacs.Paper.S09.MyRules

/-! Sizes of the actual representations used at pp. 88–89.
These bounds charge explicit string lengths and full traversals.
They do not assert the cellular realization of a traversal or of
an arithmetic primitive. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

open Gacs.Strong (Triple)
variable {q : ℕ}

/-- One bit of continuation per bit of data and one stop
bit give the indicated fixed overhead. -/
theorem string_size (xs : Bits) :
    ((many bit).write xs).length = 2*xs.length+1 := by
  change (writeMany bit xs).length = _
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [writeMany,List.length_cons,List.length_append,ih]
    change 1+(2*xs.length+1)+1 = _
    omega

/-- Parameters occur once each in the description, even
when named repeatedly by the rules. -/
theorem parameters_size (args : Params) :
    (parameters.write args).length = 2*(args.map List.length).sum + 2*args.length + 1 := by
  change (writeMany (many bit) args).length = _
  induction args with
  | nil => rfl
  | cons x xs ih =>
    simp only [writeMany,List.length_cons,List.length_append,string_size,ih,List.map_cons,List.sum_cons]
    omega

/-- Concatenating two rule lists costs the full lengths of
both, omitting only the first stop bit. -/
theorem parallel_size (P R : Rules) :
    (rules.write (P++R)).length + 1 = (rules.write P).length + (rules.write R).length := by
  simp only [rules_length,List.map_append,List.sum_append,List.length_append]
  omega

/-- A pfor expanded as a list of subrules charges every copy
of every instruction, irrespective of duplicated operands. -/
theorem pfor_size {I : Type} (order : List I) (body : I → Rules) :
    (rules.write (order.flatMap body)).length =
      (order.map (fun i => (rules.write (body i)).length - 1)).sum + 1 := by
  induction order with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons]
    have e := parallel_size (body x) (xs.flatMap body)
    have l := rules_length (body x)
    omega

/-- The complete string after Interpr contains the rule and
parameter block once and three consecutive q-bit words. -/
theorem input_size (P : Rules) (args : Params) (r : Triple q) :
    (formInput P args r).length = (text P args).length + 3*q := by
  simp only [formInput,inputsOf,List.length_append,List.length_ofFn]
  omega

/-- Storage of that string is linear in program and state
size, including the mandatory input distribution cost of §9.1. -/
theorem input_fits (P : Rules) (args : Params) (r : Triple q) :
    (formInput P args r).length ≤ 3*((text P args).length + q + 1) := by
  rw [input_size]
  omega

/-- A full traversal per instruction, plus a separate full
traversal for setup, fits the time scale in Theorem 9.2. The
claim only bounds the sum of the traversed lengths. -/
theorem traversal_charge (P : Rules) (args : Params) (r : Triple q) (pos : 0 < q) :
    (P.length+1) * (formInput P args r).length ≤ 3*((text P args).length+1)^2*q := by
  have cost : P.length+1 ≤ (text P args).length+1 := by
    rw [text_length,rules_length]
    omega
  have aux := Nat.mul_le_mul_left (text P args).length pos
  have l : (formInput P args r).length ≤ 3*((text P args).length+1)*q := by
    rw [input_size,Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_one] at aux
    omega
  exact (Nat.mul_le_mul cost l).trans_eq (by ring)

end
end Gacs.Paper.Nine
