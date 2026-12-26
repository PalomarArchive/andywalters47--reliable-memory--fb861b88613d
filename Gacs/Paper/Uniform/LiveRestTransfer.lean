module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveCold23
public import Gacs.Paper.Uniform.LiveRestPacket

/-! §19.12. Any old mail, arbitrary latch and any visibility of the neighbors. The terminal write really copies old Hold into Util. A repeated call before the write leaves Hold alone. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open scoped Template.Eval
namespace Rest



variable {z : Sample} (p : Plan)
    (md : p.mode = .guarded) (member : (current z).head.member = true)
    (l : idleAge z.s (current z).head.age)

include md member l
theorem held (fee : calendarFee p.setup ≤ z.s.plan.R) (no : Access.cut z = false) :
    (p.call z).effect.mail.narrow 8 = (current z).old.narrow 8 := by
  have r : quiet (Gacs.Paper.Uniform.Live.Deck23.stage z.s (looks (Access.input z))) 8 := by
    have a : ∀ j, Slot.hold ≠ Slot.retrieved j := by intro j;cases j <;> decide
    have b : ∀ j, Slot.hold ≠ Slot.received j := by intro j;cases j <;> decide
    exact Prod.mk.inj (Gacs.Paper.Uniform.Live.Deck23.stage_spared _ _ Slot.hold false (by decide) a b)
  rw [Access.wovenBits _ _ _ (.inr (by decide)),unrouted p fee l,ops p md member l,Access.narrowOps,Access.pending,waiting p l]
  simp only [no,Bool.false_eq_true,ite_false]
  change weave _ (visible (merge (mirror _) {}) _) 8 = _
  simp [weave,visible,merge,mirror,r.1,r.2,show Ribbon.stored 8 = true by decide,actBit,screen]
  rfl

theorem transfers (fee : calendarFee p.setup ≤ z.s.plan.R) (yes : Access.cut z = true) :
    (p.call z).effect.mail.narrow 2 = (current z).old.narrow 8 := by
  let o := Gacs.Paper.Uniform.Live.Deck23.stage z.s (looks (Access.input z))
  have r : quiet o 2 := Prod.mk.inj (spares z.s (looks (Access.input z)) false false false)
  rw [Access.wovenBits _ _ _ (.inr (by decide)),unrouted p fee l,ops p md member l,Access.narrowOps,Access.pending,waiting p l]
  simp only [yes,ite_true]
  change weave _ (visible (merge (mirror (finish o)) {}) _) 2 = _
  have a : (finish o).move 2 = none := r.1
  have b : (finish o).action 2 = .copy (none,8) := rfl
  simp [weave,visible,merge,mirror,a,b,show Ribbon.stored 2 = true by decide,
    show sharedSlot 2 = true by decide,actBit,screen,copyShown,absent]
  rfl

end Rest

end
end Gacs.Paper.Uniform.Live.Systematic
