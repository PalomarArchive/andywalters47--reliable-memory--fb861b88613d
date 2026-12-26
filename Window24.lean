module

public import Ports.Filled
public import View24

/-! commonLatch on the joint tree, 24 Dec. **The field `MailTime.Window` for clear tasks, from three named inputs.**
`Rule` (the receiver's rule for one call), `Single` (the mail for one sample at one cell) and `FilledC` (the arm
stands, for a clear task): the same three inputs as CLAUDE_1's `ports_filled` for struck tasks, with the arm stated
for tasks whose body is not hit. No honest path, sender or common date is assumed: the sample is one of sixteen kept
by the receiver's own rule, sound for both sides by counting, and read off each side's own mask. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open Cradle.Glass Duet Duet.Any Loading Live.Recover Gap15
open scoped Classical
noncomputable section
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
  {q : Six.Schedule (completed e).window} {scar : Fin 2 → ℕ} {a b c d t v₀ T : Time} {k : Bool} {z : ℕ → Take} {w : j.U.S}
  {o y : ℤ} {lo hi : ℕ → Time} {m : ℕ} {lost : Finset ℕ}


/-- **The window of one clear task.** -/
theorem window_clear (R : Shelter.Rule j) (S : Shelter.Single j) (F : Shelter.FilledC g j) (init : j.startBirth)
    (seen : MailTime.seen g j) : MailTime.Window g j := by
  intro e cold wide _ _
  obtain ⟨z,lo,hi,lost,W,Rel,five,keep⟩ := Shelter.clear_relay_at R S F e init wide cold
  have cap := Twenty.captured_first j.gridline (reads_safe init) e.openAt e.event
  obtain ⟨vL,scL⟩ := Clear24.side_clean wide cold false
  obtain ⟨vR,scR⟩ := Clear24.side_clean wide cold true
  let v : Bool → Time := fun k => if k then vR else vL
  have sc : ∀ k, Clear24.SideClean e k (v k) := by
    intro k
    cases k
    exacts [scL,scR]
  obtain ⟨m,on,use,sound,offs,quiet⟩ := Thrust.one_sound_clear lost five init wide cold sc cap Rel.cal Rel.first Rel.apart
  choose site side far truth using fun k =>
    Rel.truthful_clear (Thrust.first_word init seen) init wide cold sc on use quiet offs (sound k)
  choose scar mask using fun k => Thrust.band_mask wide (side k)
  obtain ⟨top,b,date,paid,last⟩ := firstHigh j e (Assembly.receiver.room g) init cold
  have soon := Rel.cal.soon m on _ ⟨le_rfl,Rel.cal.span m on⟩
  exact ⟨top,b,date,paid,last,lo m,soon,view_of_kept init cold ⟨b,date,paid,last⟩ soon (fun k => (mask k).zero)
    (keep m on) fun k => truth k (scar k) (mask k)⟩

/-- **The field for clear tasks**, from the receiver's rule, the mail for one sample at one cell, and the arm. -/
theorem direct_clear (R : ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth → Shelter.Rule j)
    (S : ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth → Shelter.Single j)
    (F : ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth → Shelter.FilledC g j) :
    ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth → MailTime.seen g j → MailTime.Window g j :=
  fun g j init seen => window_clear (R g j init) (S g j init) (F g j init) init seen

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.window_clear
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.direct_clear
