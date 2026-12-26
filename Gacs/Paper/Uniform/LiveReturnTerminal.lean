module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveReturnGrow

/-! §19.12. Precise idle and terminal packet effects. Grow and
Finish never select a stack destination, and the low Util slot
at Finish reads the old low Hold through the hardware command. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.ReadBack
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


theorem noStackAt (a : Bool) (o w : Orders) (f : Bool → Bool) (e : o.put = none ∧ o.get = none) :
    let r := visible (Live.merge (if a then finish o else o) w) f
    r.put = none ∧ r.get = none := by cases a <;> exact e

variable {z : Sample}
    (p : Plan) (md : p.mode = .guarded) (member : (current z).head.member = true)
    (g : Rest.idleAge z.s (current z).head.age)
include md member g

theorem noStack :
    let o := (p.call z).effect.orders
    o.put = none ∧ o.get = none := by
  rw [Access.orders,Rest.ops p md member g]
  have a := Gacs.Paper.Uniform.Live.Deck23.stage_only z.s (looks (Access.input z))
  exact noStackAt (Access.cut z) _ (Access.wideOps p z) (Access.sees z) a

theorem keeping (e : Access.cut z = false) :
    Mail.code (p.call z).effect.orders Slot.hold false = Mail.idle := by
  have r : quiet (Gacs.Paper.Uniform.Live.Deck23.stage z.s (looks (Access.input z))) 8 := by
    have a : ∀ j, Slot.hold ≠ Slot.retrieved j := by intro j;cases j <;> decide
    have b : ∀ j, Slot.hold ≠ Slot.received j := by intro j;cases j <;> decide
    exact Prod.mk.inj (Gacs.Paper.Uniform.Live.Deck23.stage_spared _ _ Slot.hold false (by decide) a b)
  rw [Access.orders,Rest.ops p md member g,Access.wideOps,Access.codecRows,
    Access.pending,Rest.waiting p g,e,ite_eq_right (by decide)]
  have y := Rest.visibleKeep z _ _ r
  exact Prod.mk.injEq _ _ _ _ |>.mpr y

theorem writes (e : Access.cut z = true) :
    Mail.code (p.call z).effect.orders Slot.util false = Mail.read none (low Slot.hold) := by
  let o := Gacs.Paper.Uniform.Live.Deck23.stage z.s (looks (Access.input z))
  have a : (finish o).move 2 = none := (Prod.mk.inj (Rest.spares z.s (looks (Access.input z)) false false false)).1
  have b : (finish o).action 2 = .copy (none,8) := rfl
  rw [Access.orders,Rest.ops p md member g,Access.wideOps,Access.codecRows,
    Access.pending,Rest.waiting p g,e,ite_eq_left rfl]
  change let a := visible (Live.merge (finish o) {}) (Access.sees z)
         (a.move 2,a.action 2) = (none,Act.copy (none,8))
  simp [visible,Live.merge,a,b,screen,copyShown,absent]


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
