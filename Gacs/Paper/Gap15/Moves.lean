module

public import Gacs.Paper.Gap15.Return
public import Gacs.Paper.S17.Offer

/-! G → 15.12, 15.16. Charge both directions of arbitrary boundary histories in the same coordinate and the same time unit. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {a b : Time} {v w : Tip s}

/-- The edge moves out only on a real animation. The donor's
read and new child's number must be those of the same execution. -/
structure Revival (d : Stay A v a b) where
  u : Ten.Input (Repair s)
  j : Bool
  delay : Counter p₁
  seen : u.side j = (d.reads d.ticks).u.center
  call : Seventeen.reviver u j delay = .animate
  child : FrontRead s
  wrote : child.u.center.healing = Seventeen.revivedCount u j delay

variable {d : Stay A v a b} (e : Revival d)

/-- The child's physical number increases by one, so at every
point of an arbitrary outward excursion debt is representable. -/
theorem Revival.number :
    e.child.u.center.healing.val = v.read.u.center.healing.val+1 := by
  have g := (Seventeen.reviver_data _ _ _ e.call).2.2.2.2.1
  rw [e.wrote,g,e.seen,d.number d.ticks le_rfl]

def Revival.tip : Tip s :=
  ⟨v.x-1,e.child,v.debt+1,e.number.symm ▸ Nat.succ_le_succ v.witnessed⟩

include e in
/-- The reviving read cannot come from a previously decaying
donor. Its maximum duration is just one marking delay plus edges. -/
theorem Revival.clock :
    flag v = false ∧ b ≤ a+(outCost:Time)*s.high := by
  apply d.outward
  rw [← e.seen]
  exact (Seventeen.reviver_data _ _ _ e.call).2.2.1

/-- The three possibilities at a continuing boundary. Crossing
the old base is free to start a fresh arm with new timers. When
a previous site is revisited its intervening controls are required.
No net improvement or bound on the number of returns is assumed. -/
inductive Motion (d : Stay A v a b) : Tip s → Prop
  | outward (z : Revival d) : Motion d z.tip
  | back {w : Tip s} (site : v.x < w.x) (same : base v = base w)
      {p : FrontRead s} (h : Behind p w.read) : Motion d w
  | beyond {w : Tip s} (exit : base v < w.x) : Motion d w

/-- Every complete movement of this boundary pays for its
actual dwell time, measured at the upper clock. -/
theorem Motion.price (q : Motion d w) :
    ∃ n : ℕ, b ≤ a+(n:Time)*s.high ∧ paidSteps v+n ≤ paidSteps w ∧ 0 < n := by
  cases q with
  | outward z =>
    exact ⟨outCost,z.clock.2,outward_credit _ _ rfl rfl z.clock.1,by decide⟩
  | back site same h =>
    have r : w.debt < v.debt := by unfold base at same; omega
    exact ⟨retreatCost v,d.retreat,inward_credit v w same r h.mark.2,
      by unfold retreatCost; split <;> decide⟩
  | beyond exit =>
    exact ⟨retreatCost v,d.retreat,pass_credit v w
      (exit.trans_le (le_add_of_nonneg_right (by positivity))),
      by unfold retreatCost; split <;> decide⟩

end
end Gacs.Paper.Gap15
