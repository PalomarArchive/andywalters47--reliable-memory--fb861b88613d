module

public import Gacs.Paper.S17.Relight.EventFull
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

/-! §17.2. Reduce service to concrete changes, bids or a sustained split. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



/-- The prior rear and synchronization assumptions are both removed
from the residual task. A non-event slot delivers actual membership
for the two required dwells. -/
theorem events : EventGoal := by
  intro p d j e i v a b r n q f init big shape index
  let u := slot j v n
  have l : 0 < r.L := lt_of_lt_of_le (by decide) shape.l
  have h : r.R < j.s.Q := by have := shape.h;omega
  obtain ⟨start,last⟩ := slot_dates (j:=j) v l h index
  by_cases out : e.planted r a (j.warmEnd u r)
  case neg => exact .inr (.outside (fun ok => out (through_slots q f shape last ok)) out)
  by_cases stay : Chain.stays j e.y r (purged j.A u) (j.warmEnd u r)
  case neg =>
    obtain ⟨w,date,k,low,high,sw,gone,old,_⟩ := Chain.losing stay
    exact .inr (.death k low high ⟨w,date,sw,gone,old⟩)
  by_cases new : e.arrival r (purged j.A u) (j.warmEnd u r)
  · exact .inr (.entered stay new)
  have kept := q.ridge_held f shape.l shape.h shape.cover (le_self_add.trans start) last out stay
  have fixed := fixedBand q f init big start last out kept new
  by_cases lost : Chain.LostBid j e.y r (purged j.A u) (j.warmEnd u r)
  · exact .inr (.bid fixed lost)
  have rear := backed q f init big shape start last out kept new
  have front := front_of_live q f init big shape start last out stay rear lost
  have cells := full_slot f fixed front
  by_cases apart : e.splitPair r (purged j.A u) (j.observeAt u r)
  · exact .inr (.pair cells apart)
  exact .inl (ready_row q f shape start last out cells kept apart)
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
