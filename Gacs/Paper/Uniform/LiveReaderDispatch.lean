module

public import Gacs.Paper.Uniform.LiveReaderTerminal

/-! §§9.9, 19.1. Compute the field duration and validation price in the literal. Only the interior pulse of each three-age group, inside the carrier width and before the paid end, may issue a row. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Parity.Syntax (branch fieldWidth fullCount slot coord)
variable (u : Demand m 144 D)

def header : Form m 40 (fun t => panel (D t).level Access.fixed) :=
  ((Desk.beginWord m Access.fixed).add (Form.const 1)).widen.change (by
    intro t _;rw [u.sameLevel];rfl)

def destination : Form m 160 (fun t => (Receiver.out (D t).output.slot).val) :=
  ((Parity.Syntax.slot u).mod (Form.const Slot.boxes)).widen

def bill : Form m 50 (fun t => Receiver.limit (D t).level (panel (D t).level Access.fixed)) :=
  let length := solveTime (fieldWidth u).widen (fullCount u).widen
  let tests := (Form.const 191).mul (timeTile (header u))
  length.add (tests.add (Form.const 16)).widen

def rows (z : Form m 146 Z) :
    Wiring m 199 (fun t => Receiver.orders (D t).level (panel (D t).level Access.fixed)
      (D t).input.slot (Receiver.out (D t).output.slot) (Z t) (D t).addr.toNat) :=
  let limit := solveTime (fieldWidth u).widen (fullCount u).widen
  let terminal := final (level u) (header u) (Systematic.location u) (z.sub limit.widen)
    (T:=fun t => Receiver.out (D t).output.slot) (destination u)
  first u z terminal

def window (z : Form m 146 Z) :
    Wiring m 200 (fun t => Receiver.gated (D t).level (panel (D t).level Access.fixed)
      (D t).input.slot (Receiver.out (D t).output.slot) (Z t) (D t).addr.toNat) :=
  let n := (fullCount u).add (Form.const 8)
  let size := n.mul (fieldWidth u).widen
  branch (((coord u).lt size.widen).widen (e:=198)) (rows u z) Wiring.clear

def dispatch : Wiring m 201 (fun t => Receiver.launch (D t)) :=
  let warm := (Form.const 2).mul (Parity.Syntax.cells u)
  let r := u.tick.sub warm.widen
  let z := r.div (Form.const 3)
  let tick := (r.mod (Form.const 3)).eq (Form.const 1)
  let go := Live.Test.both tick (z.lt (bill u).widen).widen
  branch (go.widen (e:=199)) (window u z) Wiring.clear

end
end Gacs.Paper.Uniform.Live.Recover.Script

