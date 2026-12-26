module

public import Gacs.Paper.Frontier.WorkBandTrigger
public import Gacs.Paper.Frontier.ScarResponse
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

/-! §20.2. The direct lower dwell bound for every clear task uses only the startup fact. No outer arm guard, relight, successful transfer, clock history, or progress on the other side is needed. -/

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
variable (j : Stage D δ) (e : j.Task)
  (room : Lift21.wideEnough ≤ j.s.plan.R) (init : j.startBirth)
  (clear : e.clearWork)
include room init clear

theorem minimum : e.u+j.s.next.low ≤ e.v := by
  let q := Closed.fromPair j e.x e.a e.u e.v e.openAt e.event
  have big := room_of_width _ room
  have service : q.window.scarResponse := by
    rintro i v a b _ ⟨k,_,x,w,hit,_⟩
    exact (clear w ⟨x,hit⟩).elim
  exact q.paid_duration big (j.guarded_handover room init)
    (q.window.recover_scar (Gap15.affordable big) service)

omit room init in
theorem noScar (i : ℕ) :
    ¬(Closed.fromPair j e.x e.a e.u e.v e.openAt e.event).window.scar i := by
  rintro ⟨x,w,hit,_⟩
  exact clear w ⟨x,hit⟩

theorem directGuard : j.pitchGuard e.x (seedAt j.s e.u) e.v := by
  intro i on t date
  have near := seed_date (fundedStart j e room init clear)
  exact (Closed.fromPair j e.x e.a e.u e.v e.openAt e.event).window.outside_scar
    on (near.ge.trans (add_le_add_left date.1 _)) date.2 (noScar j e clear _)

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
