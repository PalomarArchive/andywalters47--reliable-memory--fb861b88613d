module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveCold23
public import Gacs.Paper.Uniform.LiveScalarGrow

/-! §19.12. Finish installs scalar check bits from the high Hold rail into the high Util rail, along with the existing low information transfer. The last read is of old Hold. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun
open Rest

variable {z : Sample} (p : Plan)
    (md : p.mode = .guarded) (member : (current z).head.member = true)
    (l : idleAge z.s (current z).head.age)

include md member l
theorem heldHigh (fee : calendarFee p.setup ≤ z.s.plan.R) (no : Access.cut z = false) :
    (p.call z).effect.mail.narrow 9 = (current z).old.narrow 9 := by
  have r : Systematic.quiet (Gacs.Paper.Uniform.Live.Deck23.stage z.s (looks (Access.input z))) 9 := by
    have a : ∀ j, Slot.hold ≠ Slot.retrieved j := by intro j;cases j <;> decide
    have b : ∀ j, Slot.hold ≠ Slot.received j := by intro j;cases j <;> decide
    exact Prod.mk.inj (Gacs.Paper.Uniform.Live.Deck23.stage_spared _ _ Slot.hold true (by decide) a b)
  rw [Access.wovenBits _ _ _ (.inr (by decide)),Rest.unrouted p fee l,Rest.ops p md member l,Access.narrowOps,Access.pending,Rest.waiting p l]
  simp only [no,Bool.false_eq_true,ite_false]
  change weave _ (Live.visible (Live.merge (mirror _) {}) _) 9 = _
  simp [weave,Live.visible,Live.merge,mirror,r.1,r.2,show Ribbon.stored 9 = true by decide,actBit,screen]
  rfl

theorem transfersHigh (fee : calendarFee p.setup ≤ z.s.plan.R) (yes : Access.cut z = true) :
    (p.call z).effect.mail.narrow 3 = (current z).old.narrow 9 := by
  let o := Gacs.Paper.Uniform.Live.Deck23.stage z.s (looks (Access.input z))
  have r : Systematic.quiet o 3 := Prod.mk.inj (spares z.s (looks (Access.input z)) false false true)
  rw [Access.wovenBits _ _ _ (.inr (by decide)),Rest.unrouted p fee l,Rest.ops p md member l,Access.narrowOps,Access.pending,Rest.waiting p l]
  simp only [yes,ite_true]
  change weave _ (Live.visible (Live.merge (mirror (finish o)) {}) _) 3 = _
  have a : (finish o).move 3 = none := r.1
  have b : (finish o).action 3 = .copy (none,9) := rfl
  simp [weave,Live.visible,Live.merge,mirror,a,b,show Ribbon.stored 3 = true by decide,
    show sharedSlot 3 = true by decide,actBit,screen,copyShown,absent]
  rfl


theorem oldHold (fee : calendarFee p.setup ≤ z.s.plan.R) (no : Access.cut z = false) (j : Bool) :
    (p.call z).effect.mail.narrow (Slot.box Slot.hold j) =
      (current z).old.narrow (Slot.box Slot.hold j) := by
  cases j
  · exact Rest.held p md member l fee no
  exact heldHigh p md member l fee no

theorem pairedReset (fee : calendarFee p.setup ≤ z.s.plan.R) (yes : Access.cut z = true) (j : Bool) :
    (p.call z).effect.mail.narrow (Slot.box Slot.util j) =
      (current z).old.narrow (Slot.box Slot.hold j) := by
  cases j
  · exact Rest.transfers p md member l fee yes
  exact transfersHigh p md member l fee yes


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

