module

public import Gacs.Paper.Uniform.Calculate

/-! I → 19.5. The right wall is determined by lengths
available to the literal program itself. Every temporary
precision charge is paid by the actual program text.
No hidden knowledge of the interpreter's working space. -/

@[expose] public section

namespace Gacs.Paper.Uniform
open Nine Reader
noncomputable section

private theorem atom_size (u : Nine.Atom) :
    Expr.charge u ≤ 1+(atom.write u).length := by
  cases u <;> try exact Nat.le_add_right _ _
  rename_i n
  change n.log2+1 ≤ 1+(true::true::false::number.write n).length
  rw [List.length_cons,List.length_cons,List.length_cons,number_size]
  omega

private theorem charge_size (xs : List Nine.Atom) :
    Expr.weight xs ≤ ((many atom).write xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons u us ih =>
    change Expr.charge u + Expr.weight us ≤ (true::(atom.write u ++ (many atom).write us)).length
    rw [List.length_cons,List.length_append]
    have := atom_size u
    omega

private theorem operation_size (op : Operation) :
    reserve op ≤ (operation.write op).length := by
  cases op <;> try exact Nat.zero_le _
  rename_i ts
  change Expr.weight ts ≤ (true::true::true::(many atom).write ts).length
  simp only [List.length_cons]
  have := charge_size ts
  omega

private theorem instruction_size (i : Instruction) :
    reserve i.op ≤ (instruction.write i).length := by
  change reserve i.op ≤ (((many inequality).write i.tests) ++
    (slice.write i.target ++ (operation.write i.op ++ (many fieldArg).write i.args))).length
  simp only [List.length_append]
  have := operation_size i.op
  omega

theorem precision_paid (P : Rules) :
    (P.map fun i => reserve i.op).sum ≤ (rules.write P).length := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons i P ih =>
    rw [List.map_cons,List.sum_cons]
    change reserve i.op + _ ≤ (true :: (instruction.write i ++ rules.write P)).length
    rw [List.length_cons,List.length_append]
    have := instruction_size i
    omega

end
end Gacs.Paper.Uniform
