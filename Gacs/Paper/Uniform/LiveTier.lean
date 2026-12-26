module

public import Gacs.Paper.Uniform.LiveLevels

/-! I → 19.5. Recover control, utility and command
boundaries inside the upper parameter block. All variable
parts are computed, including the next head and the exact
bit lengths of its endpoint fields. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Scale
open Twelve Template Frontier
open scoped Classical
noncomputable section

variable {m : ℕ} {u : Sample → Level} (v : Scale m u)

def fiveQ : Form m 9 (fun t => 5*(u t).Q) := (Form.const 5).mul v.q
def last : Form m 15 (fun t => (u t).U + 5*(u t).plan.R*(u t).Q) :=
  v.U.add ((((Form.const 5).mul v.r).widen.mul v.q).widen)
def address : Form m 11 (fun t => (Binary.address (u t)).width) := v.fiveQ.clog
def residence : Form m 16 (fun t => 100*(u t).U+1) :=
  ((Form.const 100).mul v.U).add (Form.const 1)

def width : Form m 22 (fun t => Binary.width (u t)) :=
  let a := (Form.const 3).mul v.fiveQ.clog
  let b := (Form.const 2).mul v.U.clog
  let c := (v.fiveQ.add (Form.const 1)).clog
  let d := v.last.clog
  (((((a.widen.add b).add c.widen).add d.widen).add v.residence.clog.widen).add (Form.const 337)).change
    (by intro x _; exact (Fabric.control_width _).symm)

def head : Form m 21 (fun t => (Binary.head (u t)).width) :=
  let a := (Form.const 3).add v.address
  let b := (a.widen.add v.U.clog).add (Form.const 2)
  b.widen.change (by
    intro x _
    have c : Binary.kind.width = 3 := by decide
    simp only [Binary.head,Binary.pair,Binary.bit,Binary.via,Binary.number,c]
    omega)

def count : Form m 1 (fun t => Twenty.mailCount (u t)) :=
  (Form.const m).change (by intro t h; unfold Twenty.mailCount; rw [v.common]; exact h.1.symm)

def commands : Form m 16 (fun t => Store.wide (u t)) :=
  let copy := ((Form.const 1).add v.pp.clog).add (Form.const (Nat.clog 2 m))
  (((Form.const 2).add ((Form.const 2).mul copy)).add (Form.const (Names.bodyBits m))).widen.change
    (by
      intro t h
      have c : Twenty.mailCount (u t) = m := by
        unfold Twenty.mailCount; rw [v.common]; exact h.1
      unfold Store.wide Bus.orderBits Bus.gateBits Bus.moveBits Bus.copyBits Bus.mailboxBits
      rw [c]
      rfl)

def high : Form m 22 (fun t => Template.overhead (u t)) :=
  let left := (Form.const 1).add ((Form.const 5).mul v.address)
  let n := (Form.const 217).add ((Form.const 70).mul v.U.clog)
  let bits := n.add (((Form.const 3).mul v.commands).widen)
  (left.widen.add bits).widen

end
end Gacs.Paper.Uniform.Live.Desk.Scale
