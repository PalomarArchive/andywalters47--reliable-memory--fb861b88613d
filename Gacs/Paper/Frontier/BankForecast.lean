module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandWidthBack

/-! §19.11 → §20.2. The computed and voted strip specifies every bit of the exact upper deterministic transition. The last bit is its physical draw, whose distribution is a separate obligation. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Finish
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)



variable {x : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)

def projected (x : Ten.Input j.U.S) :=
  Desk.header (message a.frame j.n x)
    (Desk.answer (machine (Live.Recover.Receiver.literal 305 128)) (message a.frame j.n x))

theorem issuedExact (clean : j.proper x) :
    issued a j x = (j.U.Tr x).1 := by
  let z := message a.frame j.n x
  let w := machine (Live.Recover.Receiver.literal 305 128)
  have valid : Table.clean z := padded (s:=j.s) (Physical.slots j.s) x clean.1
  have equal : (Table.output w z).1 = w.updated z :=
    Binary.injective z.s ((Table.executed w z valid).1.trans (w.control Template.calls z))
  have eq := WidthZero.transition (w.rules Template.calls) (Template.settings j.s (Physical.slots j.s))
    (widen j.s (Physical.slots j.s) x)
  rw [rolled (s:=j.s) (Physical.slots j.s) x] at eq
  have h : issued a j x = (Upper.tr (a.design.lev j.n) (a.design.slots j.n) a.design.program.rules
      (a.design.args j.n) x).1 := equal.symm.trans (congrArg Prod.fst eq)
  exact h.trans (congrArg Prod.fst (j.rule_proper clean)).symm

theorem forecast (clean : j.proper x) :
    projected a j x = Desk.narrow (s:=j.s) (a:=Ribbon.Solo j.s) (false,j.U.Tr x) :=
  (thinWord (s:=j.s) (machine (Live.Recover.Receiver.literal 305 128)) (Physical.slots j.s) x clean.1).trans
    (congrArg (fun z => Desk.narrow (s:=j.s) (a:=Ribbon.Solo j.s) (false,z)) (j.rule_proper clean)).symm

def toss (o : ℤ) (lo hi : Time) := captured a j o lo hi (Desk.stem Access.fixed j.s)

end Finish
end
end Gacs.Paper.Frontier.WorkBand
