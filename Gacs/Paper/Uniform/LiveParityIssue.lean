module

public import Gacs.Paper.Uniform.LiveParityOperation

/-! §§9.9, 19.1. A single arithmetic expression template
for the entire variable-width multiplier. The code size and
scratch box numbers are independent of level and field degree. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


open Template
open scoped Classical
variable {m : ℕ} {W A B Z I : Sample → ℕ}

def issuePair (w : Form m 165 W) (a : Form m 166 A) (b : Form m 166 B)
    (z : Form m 165 Z) (i : Form m 166 I) : Wiring m 189 (fun t =>
      pair (W t) (A t) (B t) (Z t) (I t)) :=
  let size := (Form.const 2).mul w
  let u := line tmpL (sendTerm left tmpL a z.widen i)
  let v := line tmpR (sendTerm right tmpR b (z.sub w) i)
  let f := line term (bitMask w.widen a b i)
  let finish := Wiring.choose (z.widen.eq (size.add (Form.const 1)))
    (line sum (Operation.fixed (.xor (none,acc) (none,term))))
    (line acc (Operation.fixed (.copy (none,sum))))
  let stage := Wiring.choose ((z.widen.eq size).widen (e:=183)) f finish.widen
  let second := Wiring.choose ((z.widen.lt size).widen (e:=185)) v.widen stage
  Wiring.choose ((z.lt w).widen (e:=187)) u.widen second

def issueProduct (w : Form m 162 W) (z : Form m 162 Z) (i : Form m 162 I) :
    Wiring m 191 (fun t => product (W t) (Z t) (I t)) :=
  let size := ((Form.const 2).mul w).add (Form.const 3)
  let q := (z.sub (Form.const 1)).widen (e:=164)
  let k := q.div size
  let body := issuePair w.widen (k.div w.widen) (k.mod w.widen) (q.mod size) i.widen
  Wiring.choose ((z.eq (Form.const 0)).widen (e:=189))
    (line acc (Operation.fixed (.fill false))) body


end
end Gacs.Paper.Uniform.Live.Parity

