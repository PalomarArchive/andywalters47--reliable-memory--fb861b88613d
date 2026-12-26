module

public import Gacs.Paper.Uniform.LiveCoding

/-! I → F. Literal transfer and gate numbers, including
the disabled interpretation at an invalid active source.
Assembling the resulting rows produces the very bus read
by the consumer, at every declared mailbox count. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template Twelve Twenty
open scoped Classical
noncomputable section
variable {m : ℕ}

namespace Operation

def port (o : Act) (i : Fin 3) :=
  if (if i = 2 then 6 else 3 + i.val) ≤ o.opcode then Link.val (o.pin i) else 0

def emitted (s : Level) (o : Act) :=
  let w := 2^Bus.moveBits s
  if o.opcode < 3 ∨ ((o.pin 0).2 < mailCount s ∧ (o.pin 1).2 < mailCount s ∧
      (o.pin 2).2 < mailCount s)
    then o.opcode + 8*(port o 0 + w*(port o 1 + w*port o 2)) else 0

private theorem readSlot (s : Level) (a : Ref) :
    Orders.source s a = if h : a.2 < mailCount s then some (a.1,⟨a.2,h⟩) else none := by
  unfold Orders.source Orders.small mailCount
  split <;> rfl

theorem material (s : Level) (o : Act) :
    emitted s o = Bus.putGate ((Orders.gate s o).getD .identity) := by
  cases o with
  | keep => rfl
  | fill b => cases b <;> rfl
  | copy a =>
    by_cases h : a.2 < mailCount s <;>
      simp [emitted,port,Act.pin,Act.opcode,Orders.gate,readSlot,
        Bus.putGate,h,Link.put]
  | xor a b | and a b =>
    by_cases h : a.2 < mailCount s <;> by_cases k : b.2 < mailCount s <;>
      simp [emitted,port,Act.pin,Act.opcode,Orders.gate,readSlot,
        Bus.putGate,h,k,Link.put]
  | vote a b c =>
    by_cases h : a.2 < mailCount s <;> by_cases k : b.2 < mailCount s <;>
      by_cases l : c.2 < mailCount s <;>
        simp [emitted,port,Act.pin,Act.opcode,Orders.gate,readSlot,
          Bus.putGate,h,k,l,Link.put]

variable {v : Sample → Act} (u : Operation m 232 v)

def fields (i : Fin 3) : Form m 238 (fun t => port (v t) i) :=
  Form.choose (Form.le (Form.const (if i = 2 then 6 else 3 + i.val)) u.code).widen (u.source i).number (Form.const 0)

def emit : Form m 246 (fun t => Bus.putGate ((Orders.gate t.bottom (v t)).getD .identity)) :=
  let good (i : Fin 3) := (u.source i).index.lt (Names.count m).widen
  let valid := Test.both (good 0).widen (Test.both (good 1) (good 2))
  let allow := Test.either (u.code.lt (Form.const 3)).widen valid
  let w := Names.move m
  let z := ((u.fields 1).widen (e := 239)).add (w.widen.mul (u.fields 2))
  let y := ((u.fields 0).widen (e := 241)).add (w.widen.mul z)
  let x := (u.code.widen (e := 243)).add ((Form.const 8).mul y)
  (Form.choose allow.widen x (Form.const 0)).change (fun t _ => material t.bottom (v t))

end Operation

def Wiring.emitted {v : Sample → Orders} (u : Wiring m 232 v) : Emit.Rows m 250 v :=
  ⟨u.put.offer.widen,u.get.offer.widen,fun i => (Link.shift (u.move i.val)).widen,
    fun i => (u.act i.val).emit.widen⟩

end
end Gacs.Paper.Uniform.Live
