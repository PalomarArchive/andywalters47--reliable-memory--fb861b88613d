module

public import Ports.Words
public import Ports.Flag
public import Finish.Island
public import Wait.Everywhere

/-! CLAUDE_1, 23 December 2026. §§8, 19.4–12, 20.2–4. The door of a struck work period, reduced to its closed
latches. If at one early date both neighbours show what the closed latches of the surviving columns hold, then the
selected pass read those two neighbours. No pass, vote, strike date or selection is left in the premise. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {t : Time}

/-- The closed latches of the surviving columns hold, for both sides, what the neighbours showed at date `t`. -/
def Banked (e : j.Task) (s : Six.Schedule (completed e).window) (t : Time) : Prop :=
  ∃ scar, Duet.Any.Columns (completed e).window s scar ∧ ∀ d, ∃ ink,
    Duet.conforms (s:=j.s) (Ribbon.receiver305 g).scale scar ink ∧
    Duet.Any.Taped (completed e).window s scar d ink ∧
    let raw := Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util ink
    let x := MailTime.momentInput g j e t
    ((j.paints (x.side d) raw ∧ Duet.Any.Tagged (completed e).window s d (x.adjacent d)) ∨
      (¬seenLetter j.U.L raw ∧ ¬seenLetter j.U.L (x.side d)))

/-- A struck period lasts at least one lower period of the next level. -/
theorem struck_long (init : j.startBirth) (e : j.Task) : e.u+j.s.next.low ≤ e.v := by
  let q := Closed.fromPair j e.x e.a e.u e.v e.openAt e.event
  exact q.paid_duration (room_of_width j.s (Assembly.receiver.room g))
    (j.guarded_handover (Assembly.receiver.room g) init) (GTargets.every_window g j init q.window)

/-- **The selected pass read both neighbours at that date.** -/
theorem Banked.door (init : j.startBirth) (e : j.Task) (run : GTargets.actual) (o : Bool)
    (early : MailTime.soon g j e t) (bank : Banked e (itinerary e run init) t) :
    Shelter.door g e (select e run init (Shelter.picked e run init o)) := by
  refine ⟨t,early,?_⟩
  rw [← chosen_arg e run init o]
  have cap := Twenty.captured_first j.gridline (reads_safe init) e.openAt e.event
  have fit := chosen_fits e run init o
  have time : t ∈ Set.Ico e.u e.v := by
    refine ⟨early.1.le,early.2.trans_lt (lt_of_lt_of_le ?_ (struck_long init e))⟩
    have pos := (limits j.s.next).2.2.1
    refine add_lt_add_right ?_ _
    rw [← NNReal.coe_lt_coe]
    have : (0:ℝ) < j.s.next.low := by exact_mod_cast pos
    push_cast
    linarith
  obtain ⟨scar,cols,sides⟩ := bank
  have old : (fromRow j.r j.h e.x e.u).2.1.kind ≠ .vac := by
    rw [← e.before.2.2]; exact e.event.2.1
  have mid := Duet.Any.centers (q:=(completed e).window) init cap (itinerary e run init)
    ((itinerary e run init).above.date.2.trans (soon_ends e)) _ fit old
  have center : (MailTime.momentInput g j e t).center = (chosen e run init o).vote.arg.center :=
    ((beforeNext j e time).trans e.before.2.2).trans mid.symm
  refine j.sees_read (center.symm ▸ mid.symm ▸ old) center (fun d => ?_)
    (fun d touch => (j.contact_hue touch).trans (congrArg j.hueOf center))
  obtain ⟨ink,code,tape,hearing⟩ := sides d
  have seen : (chosen e run init o).vote.seen d =
      Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util ink :=
    tape.seen cols code _ fit
  refine hearing.imp (fun p => ⟨(p.2.pin _ fit).symm,?_⟩) fun p => ⟨p.2,?_⟩
  · obtain ⟨c,eq⟩ := p.1
    exact ⟨c,eq.trans (congrArg (Upper.stain c) seen.symm)⟩
  exact fun on => p.1 (seen ▸ on)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Banked.door
