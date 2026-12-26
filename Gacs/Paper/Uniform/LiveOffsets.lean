module

public import Gacs.Paper.Uniform.LiveLogic

/-! I → F. Literal descriptor offsets. The only finite
multiplex here is over the fixed set of m drawer names.
The payload-index width is still the actual varying one. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Instruction
open Twelve Twenty Template
open scoped Classical
noncomputable section

variable (m : ℕ)

def scale : Form m 5 (fun t => 2^(2+2*Bus.copyBits t.s)) :=
  (Form.mul (Form.const 4) ((Names.nextCopy m).power 2)).change (by
    intro t _
    rw [pow_add,Nat.mul_comm 2 (Bus.copyBits _),pow_mul]
    rfl)

def moveShift (i : ℕ) : Form m 6 (fun t => 2^moveOffset t.s i) :=
  ((scale m).mul ((Names.move m).power i).widen).change (by
    intro t _
    unfold moveOffset
    rw [pow_add _ (2+2*Bus.copyBits t.s),Nat.mul_comm i,pow_mul]
    rfl)

def gateShift (i : ℕ) : Form m 7 (fun t => 2^gateOffset t.s i) :=
  ((moveShift m m).mul ((Names.gate m).power i).widen).change (by
    intro t h
    have k : mailCount t.s = m := h.1
    unfold gateOffset moveOffset
    rw [k,pow_add _ (2+2*Bus.copyBits t.s+m*Bus.moveBits t.s),Nat.mul_comm i,pow_mul]
    rfl)

variable {m} {a : Sample → ℕ}

def instr (i : Form m 72 a) :
    Form m 83 (fun t => gateNumber t.s (saved t) (a t)) := by
  let h := (i.scan (fun j t => 2^gateOffset t.s j)
    (fun j => (gateShift m j).widen) m).change
    (g := fun t => if a t < mailCount t.s then 2^gateOffset t.s (a t) else 0)
    (by intro t k; rw [show mailCount t.s = m from k.1])
  let v := ((Access.oldOrder m).widen.div h).mod (Names.gate m).widen
  exact Form.choose (live m).widen v (Form.const 0)

def pointer (i : Form m 72 a) :
    Form m 80 (fun t => moveNumber t.s (saved t) (a t)) := by
  let h := (i.scan (fun j t => 2^moveOffset t.s j)
    (fun j => (moveShift m j).widen) m).change
    (g := fun t => if a t < mailCount t.s then 2^moveOffset t.s (a t) else 0)
    (by intro t k; rw [show mailCount t.s = m from k.1])
  exact (Access.oldOrder m).widen.div h

def peer (i : Form m 72 a) :
    Duo m 90 (fun t => remote t.s (saved t) (a t)) :=
  let w := pointer i
  let j := (w.div (Form.const 4)).mod (Names.variablePart m).widen
  let side := ((w.div (Form.const 2)).mod (Form.const 2)).eq (Form.const 1)
  let arg := Form.choose side (Form.const (Slot.arg 2)) (Form.const (Slot.arg 0))
  let k := Test.both ((w.mod (Form.const 2)).eq (Form.const 1)) (j.lt (Calendar.count m).widen)
  let post := Test.both (live m).widen k
  Duo.choose post.widen (Duo.pair arg (j.mul (Calendar.length m).widen).widen) Duo.none

end
end Gacs.Paper.Uniform.Live.Instruction
