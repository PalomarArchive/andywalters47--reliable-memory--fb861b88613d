module

public import Gacs.Paper.Frontier.WorkBandDissent
public import Gacs.Paper.Frontier.WorkBandActive
public import Gacs.Paper.Gap15.ClockRecoveryRepeat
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

/-! §§16.4,19.5–7,20.2. A missed clean wait deadline and a
clean repetition both demand a failure at the input to at least
two program runs. In the retiring case use the physical no-return
theorem. In the other case use the actual two-bit Process tag. -/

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

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Caller.Field
open Live.Caller.Ballots
open Stage.Pending
variable (e : j.Pending) {w v₀ z t : Time}
variable (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
include f room

theorem repeatedInput (d : e.Successive w z t)
    (dry : j.clearBand e.y (leadIn j.s w) t) (stop : t ≤ e.v) :
    ∃ b ≤ z, e.atDecision w b ∧ ¬ readyAt a j e w b := by
  obtain ⟨b,bz,go,cases⟩ := repeat_case a j e f room d dry stop
  have alive := d.not_unanimous f room dry stop bz go
  refine ⟨b,bz,go,?_⟩
  rintro ⟨arg,same,data⟩
  have pass : Stretch j e.y (seedAt j.s w) b (j.s.Q/2) :=
    ⟨(e.body f go.1.2).localize,room_of_width _ room,(Caller.early e d d.initial).opening,
      Caller.firstTime e d go,go.2.2⟩
  have kept : (issued a j arg).kind ≠ .vac := by
    intro bad
    exact alive (fun i on => (retire a j pass data on).trans (decide_eq_true (.inr bad)))
  rcases cases.resolve_left alive with wipe|absent
  · have old : arg.center.2.1.kind ≠ .vac := by
      rw [same]
      exact d.repeated.active
    exact noWipe a j pass old kept data wipe
  exact absent ⟨arg,same,data⟩

end
end Gacs.Paper.Frontier.WorkBand
