module

public import Gacs.Paper.Uniform.LiveRadix
public import Gacs.Paper.Uniform.LiveDevice
public import Gacs.Paper.Uniform.LiveEmission

/-! I → F. Exactly two high-register expressions remain to
construct. This module gives their consumers on the actual
interpreter. Both terms may specialize on only one fixed
mail count for the whole tower. The decision, command tag
and occupied switch already use the same raw fields. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Nine Twelve Frontier Template
open scoped Classical Template.Eval Control
noncomputable section

structure Literal (p : Plan) (m : ℕ) where
  scalar : Form m 248 p.saved
  packet : Form m 254 p.active

namespace Literal
variable {p : Plan} {m : ℕ} (v : Literal p m) (copyBits : Eval.Adjunct Tips) (f : Boot.Suffix) (x : Sample)

def spare : Boot.Higher :=
  ⟨v.scalar.value,v.packet.value,v.scalar.code,v.packet.code⟩

def program : Template.Writer :=
  Boot.agent copyBits f v.spare

def out := Boot.out ((v.program copyBits f).rows calls) x

theorem control (h : Table.clean x) :
    (Table.output (v.program copyBits f) x).1 = (p.call x.blur).control := by
  apply Binary.injective x.s
  apply (Table.executed (v.program copyBits f) x h).1.trans
  rw [(v.program copyBits f).control calls x,p.applied]
  exact congrArg (fun d => Binary.code (Control.put d
    (Eval.commit Uniform.device Tips x.blur))) (next_blur x).symm

theorem orders (h : Shape m x) (live : (Template.next x).kind ≠ .vac) (old : x.data.center.2.1.kind ≠ .vac)
    (j : Fin (x.slots.bus x.bottom).orderBits) :
    (x.slots.bus x.bottom).order (v.out copyBits f x) j = (p.active x.blur).testBit j.val := by
  let b := x.slots.bus x.bottom
  let u := (v.program copyBits f).rows calls
  let n : Fin x.q := Fin.natAdd (b.control+b.utility) (Fin.natAdd b.portBits j)
  have a : n.val = x.order+j.val := (Nat.add_assoc _ _ _).symm
  change Boot.out u x n = _
  have k := narrow_room x
  have g : Binary.width x.s ≤ x.trailer := Nat.le_add_right _ _
  rw [Boot.outside _ _ _ (Or.inr (by omega)),Template.Rows.bits,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    a,Nat.add_sub_cancel_left]
  have e : u.order x = v.packet.value x.blur := ite_eq_right (show ¬Writer.resetAt x from fun e => e.elim live old)
  rw [e,v.packet.right x.blur h]

theorem command (h : Shape m x) (live : (Template.next x).kind ≠ .vac) (old : x.data.center.2.1.kind ≠ .vac) :
    let b := x.slots.bus x.bottom
    let a := v.out copyBits f x
    b.tag a false = updateBranch x.s (looks (input x.blur)).center.head ∧
    b.command a = expected b a (p.call x.blur).effect.orders :=
  Bus.decoded_command _ _ _ _ _ (v.orders copyBits f x h live old)

theorem order_fits (x : Sample) :
    p.active x < 2^(x.slots.bus x.bottom).orderBits :=
  Bus.active_fits _ _ _ _ _ _

end Literal
end
end Gacs.Paper.Uniform.Live.Access
