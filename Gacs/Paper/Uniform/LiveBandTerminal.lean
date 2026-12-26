module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveBandGrow

/-! §19.12. Redundancy in the two physical Pl-redun slots never changes in idle or on reset. The complement's high band moves from Hold to Util on the same reset as its low band. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


theorem finishFree (a : Bool) (o : Orders) (j : Bool) (l : k = Slot.redun ∨ k = Slot.hold)
    (r : Systematic.quiet o (Slot.box k j)) :
    Systematic.quiet (if a then finish o else o) (Slot.box k j) := by
  cases a
  · exact r
  rcases l with rfl|rfl <;> cases j <;> exact r

variable {z : Sample}
    (p : Plan) (md : p.mode = .guarded) (member : (current z).head.member = true)
    (g : Rest.idleAge z.s (current z).head.age)
include md member g

theorem kept (j : Bool) (l : k = Slot.redun ∨ k = Slot.hold) :
    Mail.code (p.call z).effect.orders k j = Mail.idle := by
  have r : Systematic.quiet (Gacs.Paper.Uniform.Live.Deck23.stage z.s (looks (Access.input z))) (Slot.box k j) := by
    have a : ∀ j, k ≠ Slot.retrieved j := by intro h;rcases l with rfl|rfl <;> cases h <;> decide
    have b : ∀ j, k ≠ Slot.received j := by intro h;rcases l with rfl|rfl <;> cases h <;> decide
    exact Prod.mk.inj (Gacs.Paper.Uniform.Live.Deck23.stage_spared _ _ k j (by rcases l with rfl|rfl <;> decide) a b)
  rw [Access.orders,Rest.ops p md member g,Access.wideOps,Access.codecRows,
    Access.pending,Rest.waiting p g]
  have a := Rest.visibleKeep z _ _ (finishFree (Access.cut z) _ j l r)
  exact (Prod.mk.injEq _ _ _ _).mpr a

theorem moves (e : Access.cut z = true) :
    Mail.code (p.call z).effect.orders Slot.util true = Mail.read none (high Slot.hold) := by
  let o := Gacs.Paper.Uniform.Live.Deck23.stage z.s (looks (Access.input z))
  have a : (finish o).move 3 = none := (Prod.mk.inj (Rest.spares z.s (looks (Access.input z)) false false true)).1
  have b : (finish o).action 3 = .copy (none,9) := rfl
  rw [Access.orders,Rest.ops p md member g,Access.wideOps,Access.codecRows,
    Access.pending,Rest.waiting p g,e,ite_eq_left rfl]
  change let a := Live.visible (Live.merge (finish o) {}) (Access.sees z)
         (a.move 3,a.action 3) = (none,Act.copy (none,9))
  simp [Live.visible,Live.merge,a,b,screen,copyShown,absent]


end
end Gacs.Paper.Uniform.Live.Parity.Bands

