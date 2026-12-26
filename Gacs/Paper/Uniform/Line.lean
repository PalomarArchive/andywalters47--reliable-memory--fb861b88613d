module

public import Gacs.Paper.Uniform.Commit

/-! I → §9.6. Interpret one complete serialized instruction.
Both tests and all operands run even if the guard fails. The
line's update changes neither the original triple nor the tail. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process
open Strong (Triple)
noncomputable section
variable {m q : ℕ} {p : Bits} {P : Rules} {F : Params} {r : Triple q}

def plan (P : Rules) (F : Params) (r : Triple q) (I : Instruction) : Plan :=
  let t := span (locate F I.target) r
  (all I.tests F r,(t.first,t.past),raw P F (values (sources I.args F r)) r I.op)

def line := sequence tests (sequence limits calcValue)
def applyLine := update line assignBit

structure Allowed (m : ℕ) (F : Params) (r : Triple q) (I : Instruction) : Prop where
  tests : ∀ a ∈ I.tests, validGuard m F r a
  target : fitsSlice m F r I.target
  arguments : ∀ s ∈ I.args, fitsSlice m F r s.field
  names : namedOp (fun s => fitsSlice m F r s.field) F I.op
  space : 2*(reserve I.op * budget F q)+1 ≤ m

def lineCost (m : ℕ) (I : Instruction) :=
  comparisons m I.tests + (128*m+175) + calcCost m I.args I.op + (36*m+25)

theorem line_run (I : Instruction) (h : Room m F r) (e : Allowed m F r I)
    (l : (rules.write P).length ≤ m) (x : Pair) :
    Acts applyLine m p (context P F r) (instruction.write I) (lineCost m I)
      x (commit (plan P F r I) x) := by
  have a := tests_run (p := p) (P := P) _ h e.tests
  have u := limits_run (p := p) (P := P) _ h e.target
  have z := calculate_run (p := p) _ _ e.names e.space h e.arguments l
  have d := assign_run (p := p) (plan P F r I) x e.target.1.2 e.target.2.2
  have v := (a.seq (u.seq z)).update d
  exact v.bound (by unfold lineCost; omega)

private theorem single_value (v : Bool) : asNat [v] = v.toNat := by
  rw [cons_value,show asNat [] = 0 by decide]
  simp

private theorem binary_bit (a w i : ℕ) (h : i < w) :
    bitAt (binary a w) i = a.testBit i := by simp [bitAt,binary,h]

/-- The result register, through the target width, is the
numerical encoding of the exact elementary operation. -/
theorem raw_bit (P : Rules) (F : Params) (xs : List Bits) (r : Triple q) (op : Operation)
    (w i : ℕ) (h : i < w) :
    (raw P F (values xs) r op).testBit i = bitAt (Nine.calculate P F w xs r op) i := by
  cases op <;> simp only [raw,builtin,numerical,values,Nine.calculate]
  · exact bit_value _ _
  · exact (binary_bit _ _ _ h).symm
  · exact (binary_bit _ _ _ h).symm
  · exact (binary_bit _ _ _ h).symm
  · exact (binary_bit _ _ _ h).symm
  · exact (binary_bit _ _ _ h).symm
  · simp only [vote_bit,value,bit_value]
    simp [bitAt,h]
  · exact (binary_bit _ _ _ h).symm
  · rw [← single_value,bit_value]
  exact (binary_bit _ _ _ h).symm

theorem argument_eq (I : Instruction) (F : Params) (r : Triple q) :
    (specialize F I).args.map (source r) = sources I.args F r := by
  simp [specialize,sources,Function.comp_def]

theorem result_bit (P : Rules) (F : Params) (I : Instruction) (r : Triple q)
    (i : ℕ) (h : i < Nine.width (specialize F I) r) :
    ((plan P F r I).2.2).testBit i = bitAt (rhs P F (specialize F I) r) i := by
  rw [rhs,argument_eq]
  exact raw_bit _ _ _ _ _ _ _ h

end
end Gacs.Paper.Uniform.Reader
