module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandLocalExchange
public import Gacs.Paper.Frontier.WorkBandCorrected
public import Gacs.Paper.Frontier.WorkBandAsSeen
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead
public import Finish.Opening

/-! §§19–20. A sufficient input boundary at the first high row. Require the actual argument inputs of two agreeing runs, the clean centre and the visible ports. Only a wide observation needs an exact simultaneous logical neighborhood. The terminal stamp, clock geometry and exit are no longer hypotheses. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending

variable (goal : Goal) {j : Stage (Assembly.receiver.design goal) goal.val} (e : j.Task)

/-- The argument and pins on at least two physical runs.
The second witness is a logical read of the same visible ports. -/
def supplied (hi : Time) :=
  ∃ x y : Ten.Input j.U.S,
    Two j e.x (seedAt j.s e.u) hi x ∧ j.proper x ∧
    Ten.clean j.U.L y ∧ j.sees x = j.sees y ∧
    y.center = fromRow j.r j.h e.x e.u ∧ neighborhoodAt goal e y

/-- The same logical input is used by the neighborhood test and
the output proof. Only the unread, invisible side may differ at reset. -/
theorem readsOut (init : j.startBirth) (clear : e.clearWork)
    (b : Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2))
    (date : e.u ∈ Set.Icc (seedAt j.s e.u) hi)
    (paid : seedAt j.s e.u+(lead j.s:Time)*j.s.high ≤ hi)
    (last : hi ≤ e.v) (cut : supplied goal e hi) :
    ∃ out, Run Assembly.receiver goal e out := by
  obtain ⟨x,y,pins,clean,valid,same,home,wide⟩ := cut
  have origin : x.center = fromRow j.r j.h e.x e.u :=
    (j.center_sees same).trans home
  obtain ⟨out,wired⟩ := localExchange goal e b init date
    pins clean origin paid clear last
  have ports := (congrArg (j.sees) wired.1).trans same
  have five := asSeen Assembly.receiver goal e out ports wired.2.1
  exact ⟨_,composed Assembly.receiver goal e {out with input := y} init home valid five wide⟩

def InputCut :=
  ∀ hi, Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2) →
    e.u ∈ Set.Icc (seedAt j.s e.u) hi →
    seedAt j.s e.u+(lead j.s:Time)*j.s.high ≤ hi →
    hi ≤ e.v → supplied goal e hi

theorem atFirst (init : j.startBirth) (clear : e.clearWork)
    (cut : InputCut goal e) :
    ∃ out, Run Assembly.receiver goal e out := by
  obtain ⟨hi,b,date,paid,last⟩ := firstHigh j e (Assembly.receiver.room goal) init clear
  exact readsOut goal e init clear b date paid last (cut hi b date paid last)

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
