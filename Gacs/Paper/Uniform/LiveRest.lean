module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveProgram
public import Gacs.Paper.Uniform.LiveMailPassage
public import Gacs.Paper.Uniform.LiveWatch
public import Gacs.Paper.Uniform.LiveBill

/-! §19.4 and after Process. Precise inactive intervals of the actual program. These bounds are independent of the work memory and neighbors. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open scoped Template.Eval
namespace Rest


def idleAge (s : Level) (a : ℕ) := a < s.compute ∨ s.growing ≤ a

variable {z : Sample}
variable (p : Plan)

theorem waiting (l : idleAge z.s (current z).head.age) :
    Access.job p z = blank := by
  have := stages z.s
  unfold idleAge at l
  have k : ¬((Access.visit p z).s.process ≤ (current z).head.age ∧
      (current z).head.age < (Access.visit p z).s.growing) := by
    change ¬(z.s.process ≤ _ ∧ _ < z.s.growing)
    omega
  have c : (clock (Access.visit p z).s (current z).head.age).computing = false := by
    change decide (z.s.compute ≤ _ ∧ _ < z.s.process) = false
    exact decide_eq_false (by omega)
  simp [Access.job,Visit.issue,k,Visit.compute,c]

theorem ops (md : p.mode = .guarded) (member : (current z).head.member = true)
    (l : idleAge z.s (current z).head.age) :
    Access.endingOps p z =
      let o := Gacs.Paper.Uniform.Live.Deck23.stage z.s (looks (Access.input z))
      if Access.cut z then finish o else o := by
  have c : (clock z.s (current z).head.age).closing = false := by
    have := stages z.s
    unfold idleAge at l
    exact decide_eq_false (by omega)
  simp [Access.endingOps,Access.carry,Access.selected,Access.assigned,waiting p l,
    md,Access.initialOps,member,Live.hold,c,blank,carrying,show (Reading.guarded == Reading.guarded) = true from rfl]

/-- With the calendar fee paid, the scalar transport arm of the writer is
switched off at every idle age: its whole window lies inside Process. -/
theorem unrouted (fee : calendarFee p.setup ≤ z.s.plan.R)
    (l : idleAge z.s (current z).head.age) (n : ℕ) (f : Need → Rows) (u : ℕ) (b : Orders) :
    Protection.route n f (Access.visit p z) (current z).head u b = b := by
  have st := stages z.s
  have fits : z.s.process + (Access.visit p z).total ≤ z.s.growing :=
    Visit.inTime (Access.visit p z) fee
  unfold idleAge at l
  have active : ¬(Protection.begin (Access.visit p z) ≤ (current z).head.age ∧
      (current z).head.age < Protection.endAt (Access.visit p z)) := by
    unfold Protection.endAt Protection.cut Protection.begin
    unfold Visit.total at fits
    change ¬(z.s.process + _ ≤ _ ∧ _ < z.s.process + _ + _)
    omega
  rw [Protection.route,ite_eq_right (by
    rw [Bool.and_eq_true,decide_eq_true_eq]
    exact fun h => active h.2)]

theorem spares (s : Level) (i : Ten.Input View) (k pay h : Bool) :
    Mail.code (Gacs.Paper.Uniform.Live.Deck23.stage s i) (Mail.originSlot k pay) h = Mail.idle := by
  have m : ∀ j, Mail.originSlot k pay ≠ Slot.retrieved j := by
    intro j;cases k <;> cases pay <;> cases j <;> decide
  have n : ∀ j, Mail.originSlot k pay ≠ Slot.received j := by
    intro j;cases k <;> cases pay <;> cases j <;> decide
  exact Gacs.Paper.Uniform.Live.Deck23.stage_spared _ _ _ _ (by cases k <;> cases pay <;> decide) m n

theorem visibleKeep (z : Sample) (o : Orders) (w : ℕ) (g : quiet o w) :
    quiet (visible (merge o {}) (Access.sees z)) w := by
  simp [quiet,visible,merge,g.1,g.2,screen]

theorem before (young : (current z).head.age < z.s.U-1) : Access.cut z = false := by
  rw [Access.cut,decide_eq_false_iff_not]
  exact fun h => young.ne h.1.1


def untouched (o : Orders) := o.put = none ∧ o.get = none ∧
  ∀ k pay h : Bool, quiet o (Slot.box (Mail.originSlot k pay) h)

theorem still (md : p.mode = .guarded) (member : (current z).head.member = true)
    (l : idleAge z.s (current z).head.age) (no : Access.cut z = false) :
    untouched (p.call z).effect.orders := by
  rw [Access.orders,ops p md member l,Access.wideOps,Access.codecRows,Access.pending,waiting p l]
  simp only [no,Bool.false_eq_true,ite_false]
  have g := Gacs.Paper.Uniform.Live.Deck23.stage_only z.s (looks (Access.input z))
  refine ⟨g.1,g.2,fun k pay h => ?_⟩
  apply visibleKeep
  exact Prod.mk.inj (spares z.s (looks (Access.input z)) k pay h)

theorem beforeFinish (md : p.mode = .guarded) (member : (current z).head.member = true)
    (l : idleAge z.s (current z).head.age)
    (young : (current z).head.age < z.s.U-1) :
    untouched (p.call z).effect.orders :=
  still p md member l (before young)

end Rest

end
end Gacs.Paper.Uniform.Live.Systematic
