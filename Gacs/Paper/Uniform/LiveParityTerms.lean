module

public import Gacs.Paper.Uniform.LiveParityProgram

/-! §§9.9,19.1. The fixed number of drawers, existing
directory values and actual clock stamp suffice for every
dimension. No symbol map is provided by a parameter. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

open Template
open scoped Classical
namespace Syntax
variable {m : ℕ} 

open Twelve
variable {D : Sample → Need} (u : Demand m 144 D)

def cells : Form m 40 (fun t => (D t).level.Q) :=
  (Names.address m).widen.change (by intro x _; rw [u.sameLevel])

def groupWidth : Form m 12 (fun t => (D t).level.P) :=
  (Names.members m).widen.change (by intro x _; rw [u.sameLevel])

def fieldWidth : Form m 13 (fun t => 54*(D t).level.P) :=
  (Form.const 54).mul (groupWidth u)

def halfSize : Form m 13 (fun t => Height.half (D t).level) :=
  let columns : Form m 12 (fun t => Live.columns (D t).level) :=
    (Form.use (f:=fun x => Live.columns x.s) Names.width).widen.change
      (by intro x _;rw [u.sameLevel])
  columns.div (Form.const 2)

def payloadCount : Form m 14 (fun t => Height.count (D t).level) :=
  (halfSize u).div (fieldWidth u)

def fullCount : Form m 14 (fun t => Height.checks (D t).level) :=
  let n := (Calendar.count m).widen.mul (Calendar.length m)
  ((n.widen (e:=13)).div (fieldWidth u)).change (by
    intro x _;rw [u.sameLevel];rfl)

def coord : Form m 64 (fun t => (D t).addr.toNat) := (Systematic.location u).widen
def slot : Form m 145 (fun t => low (D t).output.slot) :=
  ((Form.const 2).mul u.output.slot).change (by intro t _; rfl)

def redun : Form m 146 (fun t => high (D t).output.slot) :=
  (slot u).add (Form.const 1)

def headerTerms :
    Frames m (fun t => Header.atLevel (D t).level (D t).output.slot)
      (fun t => (D t).addr.toNat) :=
  let w := (fieldWidth u).widen (e:=64)
  let n := (fullCount u).widen (e:=64)
  let x := coord u
  let z := x.div w
  let a := (n.mul w).le x.widen
  let b := x.widen.lt ((n.add (Form.const 8)).mul w.widen)
  let k := Test.both a.widen b
  {size := cells u
   width := (fieldWidth u).widen
   lanes := Form.const 1
   count := (fullCount u).widen
   fromSlot := Form.const Header.prepared
   toSlot := redun u
   site := x
   data := x.widen
   back := (x.mod w).widen
   which := (Form.choose k ((z.sub n.widen).widen) (Form.const 8)).widen
   phase := (z.div (Form.const 1)).widen}

end Syntax


end
end Gacs.Paper.Uniform.Live.Parity

