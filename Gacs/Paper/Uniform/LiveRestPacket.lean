module

public import Gacs.Paper.Uniform.LiveCold23
public import Gacs.Paper.Uniform.LiveRest
public import Gacs.Paper.Uniform.LiveEmission

/-! §19.4 and §20.2. In both silent intervals the actual nonterminal command keeps every wide payload, Util and Display band and both addressed narrow Util bits. No restriction on neighbor values. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open scoped Template.Eval
namespace Rest



open Twenty
open Strong (Word)

variable {s : Level} (b : Bus s) (x : Word b.count) (a : Ten.Input (Packets s b.packet))
    {o : Orders} (u : untouched o)

include u in
theorem supply (k : Piece s) :
    (execute (expected b x o) a).2 (payloadAt k) = a.center (payloadAt k) := by
  change Fin.append _ _ _ = _
  refine (Fin.append_left _ _ k).trans ?_
  simp only [Command.receive,expected,u.2.1]
  rfl

include u in
theorem band (k pay h : Bool) (j : Box s) (n : j.val = Slot.box (Mail.originSlot k pay) h) :
    (execute (expected b x o) a).2 (mailAt j) = a.center (mailAt j) := by
  change Fin.append _ _ _ = _
  refine (Fin.append_right _ _ j).trans ?_
  have r := u.2.2 k pay h
  rw [← n] at r
  simp only [Command.sent,Command.offer,expected,u.1,r.1,r.2]
  rfl

variable (p : Plan) {z : Sample}
    (md : p.mode = .guarded) (member : (current z).head.member = true)
    (l : idleAge z.s (current z).head.age)

include md member l
theorem narrow (fee : calendarFee p.setup ≤ z.s.plan.R) (no : Access.cut z = false) (h : Bool) :
    (p.call z).effect.mail.narrow (Slot.box Slot.util h) =
    (current z).old.narrow (Slot.box Slot.util h) := by
  have r := Prod.mk.inj (spares z.s (looks (Access.input z)) false false h)
  change quiet _ (Slot.box Slot.util h) at r
  rw [Access.wovenBits _ _ _ (.inr (by cases h <;> decide)),unrouted p fee l,ops p md member l,Access.narrowOps,Access.pending,waiting p l]
  have f : Ribbon.stored (Slot.box Slot.util h) = true := by cases h <;> decide
  simp only [no,Bool.false_eq_true,ite_false]
  change weave _ (visible (merge (mirror _) {}) _) _ = _
  simp [weave,visible,merge,mirror,r.1,r.2,f,actBit,screen]
  rfl

end Rest

end
end Gacs.Paper.Uniform.Live.Systematic
