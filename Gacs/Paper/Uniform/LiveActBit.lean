module

public import Gacs.Paper.Uniform.LiveSample

/-! I → F. Apply the ordinary gates at a scalar terminal.
No arithmetic on a scalar can inspect a wide operand.
A masked operand is zero before evaluating the gate. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

variable {m : ℕ}

def Flag.xor {a b : Sample → Bool} (x : Flag m 229 a) (y : Flag m 229 b) :
    Flag m 234 (fun t => a t ^^ b t) :=
  (Flag.neg (Flag.beq x y)).change
    (by intro t _; dsimp only; cases a t <;> cases b t <;> rfl)

def Flag.vote {a b c : Sample → Bool} (x : Flag m 229 a) (y : Flag m 229 b) (z : Flag m 229 c) :
    Flag m 234 (fun t => majority (a t) (b t) (c t)) :=
  Flag.either (Flag.either (Flag.both x y) (Flag.both x z)) (Flag.both y z).widen

namespace Operation

theorem logic (r : Ref → Bool) (z : Bool) (op : Act) :
    (if op.opcode < 3 then (if op.opcode = 0 then z else decide (op.opcode = 2))
     else if op.opcode < 5 then
       (if op.opcode = 3 then r (op.pin 0) else r (op.pin 0) ^^ r (op.pin 1))
     else if op.opcode = 5 then r (op.pin 0) && r (op.pin 1)
          else majority (r (op.pin 0)) (r (op.pin 1)) (r (op.pin 2))) = actBit r z op := by
  cases op <;> try rfl
  rename_i b
  cases b <;> rfl

variable {v : Sample → Act} {a : Sample → Bool}

def run (q : Operation m 216 v) (old : Flag m 220 a) :
    Flag m 240 (fun t => actBit (Access.sensedBit t) (a t) (v t)) :=
  let r := (q.source 0).sample
  let s := (q.source 1).sample
  let t := (q.source 2).sample
  let low := Flag.choose (q.code.eq (Form.const 0)) old (Test.flag (q.code.eq (Form.const 2)))
  let mid := Flag.choose (q.code.eq (Form.const 3)).widen r.widen (Flag.xor r s)
  let hi := Flag.choose (q.code.eq (Form.const 5)).widen (Flag.both r s).widen (Flag.vote r s t)
  let gate := Flag.choose (q.code.lt (Form.const 5)).widen mid hi
  (Flag.choose (q.code.lt (Form.const 3)).widen low.widen gate).change
    (fun x _ => congrArg Bool.toNat (logic (Access.sensedBit x) (a x) (v x)))

end Operation
end
end Gacs.Paper.Uniform.Live
