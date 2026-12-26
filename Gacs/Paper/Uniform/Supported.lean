module

public import Gacs.Paper.Uniform.Paid

/-! I → F. Fix the syntax *before* choosing the radius.
For each design with this source, its actual level parameters
and the stated allowance on scalar utility, the interpreter,
its deadline and the complete instruction are all derived.
A physical play of this frame is a separate obligation. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Fabric
open Twelve Eleven Frontier Template
noncomputable section

variable (v : Writer) (A : ℕ) (p : Design) (n : ℕ)
  (e : affordable A (p.lev n) (p.slots n).utility) (f : funded p.plan)
  (r : threshold (v.rules calls) A p.plan.h ≤ p.plan.R)

def allowance := bill (v.rules calls) A (p.lev n) (p.slots n)

include e f r in
theorem room : (allowance v A p n).space + 1 ≤ (p.lev n).Q :=
  (paid (v.rules calls) A (p.lev n) (p.slots n) e f r).1

include e f r in
theorem clock : 3 * (allowance v A p n).time ≤ (p.lev n).compute :=
  (paid (v.rules calls) A (p.lev n) (p.slots n) e f r).2.trans (available _)

include e in
/-- All five direct evaluator leaves on the *same* design. -/
theorem fields (fixed : p.program = v.source calls (multiplier A p.plan.h))
    (args : p.args n = settings (p.lev n) (p.slots n)) :
    let c := allowance v A p n
    p.interpreter n c ∧ p.runtime n c ∧
    Upper.invisible (p.lev n) (p.slots n) p.program.rules (p.args n) ∧
    Upper.emit (p.lev n) (p.slots n) p.program.rules (p.args n) ∧
    Upper.erase (p.lev n) (p.slots n) p.program.rules (p.args n) :=
  v.fields calls (multiplier A p.plan.h) p n fixed args (narrow (v.rules calls) _ _ _ e)

/-- The two obligations that §20 consumes, with the actual
numerical space and time inequalities discharged. -/
theorem run (fixed : p.program = v.source calls (multiplier A p.plan.h))
    (args : p.args n = settings (p.lev n) (p.slots n)) :
    let t := p.frame n (allowance v A p n) (room v A p n e f r) (clock v A p n e f r)
    Twenty.compiled p.program t ∧ Twenty.instruction p.program t :=
  Template.execute v (multiplier A p.plan.h) p n fixed args
    (narrow (v.rules calls) _ _ _ e) (room v A p n e f r) (clock v A p n e f r)

end
end Gacs.Paper.Uniform.Fabric
