module

public import Cont.Law
public import Cont.Due
public import Cont.Lawful

/-! **The march of a channel arm under the arm clause.** Same text as for a growth arm, with the strength, the timer and the window of
the channel. Notions with a new meaning in this namespace: `mild`, `pressed'`, `Ready`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control
open scoped Classical
noncomputable section

/-- Weaker than a channel cell or a channel wish of direction k. -/
def mild (k : Bool) (c : Kind) : Prop := c.strength < (Kind.channel k).strength

theorem mild.up {k : Bool} {c : Kind} (w : mild k c) : SteadyBirth.mild k c := by
  unfold mild at w; unfold SteadyBirth.mild
  refine w.trans_le ?_
  cases k <;> decide

/-- A cell weaker than the channel is no left growth cell, so rule R5 does not protect it. -/
theorem mild.free {s : Level} {k : Bool} {d : Control.D s} (w : mild k d.kind) : ¬shielded d := by
  intro h
  unfold mild at w
  rw [h.1] at w
  revert w
  cases k <;> decide

/-- A cell which is weaker than the channel is not protected. This holds for each cell (`yields_all`). -/
def yields {s : Level} (k : Bool) (d : Control.D s) : Prop := mild k d.kind → ¬shielded d

theorem yields_all {s : Level} (k : Bool) (d : Control.D s) : yields k d := fun w => w.free

theorem loud_of {s : Level} {d : Control.D s} {j : Bool} {c : Kind}
    (w : ∀ g, ¬c.strength < (Fourteen.ext g (!j)).strength ∨ ¬d.growWait j g ≠ loaded _) : loud d j c :=
  w

theorem _root_.Gacs.Paper.SteadyBirth.loud.arm {s : Level} {d : Control.D s} {j : Bool} {c : Kind} (w : loud d j c) :
    ¬c.strength < (Kind.channel (!j)).strength ∨ ¬d.growWait j false ≠ loaded _ := w false

theorem compute_two (s : Level) : s.compute+2*s.Q ≤ s.U := by
  have h := stages s
  unfold Level.U Level.stop
  omega

/-- The channel window ends well before the growth window. True for each funded level (`Ext.room`). -/
class Wide (s : Level) : Prop where
  gap : s.compute+270*s.Q < Gap15.growAt s-s.Q

theorem high_far (s : Level) [w : Wide s] : s.compute ≤ Gap15.growAt s ∧ Gap15.growAt s ≤ Gap15.stopAt s := by
  have := w.gap
  refine ⟨by omega,?_⟩
  unfold Gap15.growAt
  omega

theorem compute_low (s : Level) : s.compute+2 ≤ s.U-1 := by
  have h := stages s
  omega

theorem far_enough (s : Level) [w : Wide s] : s.compute+270*s.Q < s.U := by
  have := w.gap
  unfold Gap15.growAt Gap15.stopAt at this
  omega

/-- No neighbour of an arm cell addresses it with a stronger wish. -/
def fair {s : Level} (i : Ten.Input (Control.S s)) (k : Bool) : Prop :=
  (k = true ∨ (Control.actor (i.side k)).wish (!k) ≠ .channel (!k)) ∧ (Control.actor (i.side k)).wish (!k) ≠ .growth (!k) ∧
    (Control.actor (i.side (!k))).wish k ≠ .growth k

/-- The channel timer for side j runs. -/
def pressed' {s : Level} (d : Control.D s) (j : Bool) : Prop := d.growWait j false ≠ loaded _

end
end Gacs.Paper.SteadyBirth.Chan
