module

public import Gacs.Paper.Uniform.LiveBoard

/-! I → F. Decode the complete active command into
an actual drawer read and calculation. A post takes
priority over a peer move, which precedes local logic. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Instruction.Board
open Template
open scoped Classical
noncomputable section

variable {m : ℕ} {j l n : Sample → ℕ}

def address (v : Form m 87 n) :
    Duo m 98 (fun t => reference t.s (n t)) :=
  let index := v.div (Form.const 4)
  let side := v.mod (Form.const 4)
  let ok := Test.both (index.lt (Calendar.count m).widen) (side.lt (Form.const 3))
  let neighbor := Form.choose (side.eq (Form.const 1)) (Form.const (Slot.arg 0))
    (Form.const (Slot.arg 2))
  let whereFrom := Form.choose (side.eq (Form.const 0)).widen (Form.const (Slot.arg 1)) neighbor
  let pos := index.mul (Calendar.length m).widen
  (Duo.choose ok.widen (Duo.pair whereFrom pos.widen) Duo.none).rename
    (fun t _ => (readRef t.s (n t)).symm)

def operation (port : Form m 75 l) (slot : Form m 72 j) (code : Form m 83 n) :
    Board m 112 l (fun t => micro t.s (j t) (n t)) := by
  let s := code.div (Form.const 8)
  let v := s.div (Names.move m).widen
  let w := v.div (Names.move m).widen
  let a := address ((s.mod (Names.move m).widen).widen)
  let b := address ((v.mod (Names.move m).widen).widen)
  let c := address (w.mod (Names.move m).widen)
  let tag := code.mod (Form.const 8)
  let test := fun i => tag.eq (Form.const i)
  let three := Test.both (test 6).widen
    (Test.both (Flag.yes a.present).widen (Test.both (Flag.yes b.present) (Flag.yes c.present)))
  let two := Test.both (Test.either (test 4) (test 5)).widen
    (Test.both (Flag.yes a.present) (Flag.yes b.present))
  let oneOK := Test.both (test 3).widen (Flag.yes a.present)
  let idle := one port (Form.const (Slot.arg 1))
    ((slot.mul (Calendar.length m).widen).widen)
  let vote := choose three.widen (ternary port a b c) idle.widen
  let product := binary port a b (tag.same (Form.const 4)).widen
  let pair := choose two.widen product.widen vote
  let source := choose oneOK.widen (unary port a).widen pair
  let bit := choose (test 2).widen (fill true) source
  exact choose (test 1).widen (fill false) bit

def output (port : Form m 75 l) (slot : Form m 72 j) :
    Board m 116 l (fun t => selected t.s (saved t) (j t) (offered (j t) t)) :=
  let logicTerm := operation port slot (instr slot)
  let move := peer slot
  let fromSide := choose (Flag.yes move.present).widen (unary port move.widen).widen logicTerm
  let post := one port (Form.const postSlot) (Form.const 0)
  choose (Flag.yes (offeredAt m slot)).widen post.widen fromSide

end
end Gacs.Paper.Uniform.Live.Instruction.Board
