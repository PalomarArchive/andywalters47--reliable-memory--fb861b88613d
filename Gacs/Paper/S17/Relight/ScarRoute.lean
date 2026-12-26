module

public import Gacs.Paper.Frontier.ScarResponse
public import Gacs.Paper.S17.Relight.ScarService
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

/-! §17.2. Only refer to exceptional geometry or a missing physical service on a genuine late interior strike. No case is justified by a sample count. -/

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



/-- With room on both sides, the printed purge and join jobs suffice.
Each remaining conflict records the specific physical obligation, not
a demand that this particular strategy succeed on every path. -/
inductive PendingService (e : j.RecoveryWindow) (v a b : Time) : Prop
  | margin (short : e.Marginal v)
  | middle (r : Rims j.s) (spacing : e.Padded r v) (fund : e.Rising r v b)
      (conflict : e.Interruption r v a b (v+45490*j.s.high))

/-- Residual recovery obligation. The scheduled upper and lower
clock branches consume this same predicate on requested windows. -/
def outstanding (e : j.RecoveryWindow) :=
  ∀ {i v a b r}, e.Remaining i v a b r → e.PendingService v a b → e.lit v

/-- Combining the physical cases covers the original scar quantifier.
Only the interior service theorem uses the birth and size premises. -/
theorem discharge (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (work : e.outstanding) : e.scarResponse := by
  intro i v a b q damaged
  rcases q.reduced f damaged with done|⟨r,remain⟩
  · exact done
  by_cases small : e.Marginal v
  · exact work remain (.margin small)
  obtain ⟨c,inside⟩ := fitRims v damaged small
  have shape := q.positioned inside
  rcases q.serviced_or_interrupted f init big shape with done|lost
  · exact done
  exact work remain (.middle c inside shape lost)

theorem outstanding_of_scar (run : e.scarResponse) : e.outstanding :=
  fun {_ _ _ _ _} r _ => run r.toUrgent r.hitSite
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
