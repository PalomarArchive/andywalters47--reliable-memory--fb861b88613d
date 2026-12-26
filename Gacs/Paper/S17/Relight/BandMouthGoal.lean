module

public import Gacs.Paper.S17.Relight.BandService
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

/-! §17.2. Positive test for the two outer faces in BandGoal. -/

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


/-- One field of Opportunity, reduced to physical inputs at the two
facing sites. At zero, an enabled correction must point forward.
After the initial 109 bounds a terminal decay call must still have
support in the threatened direction. The read is the real one and
the tests are needed only up to the first exterior loss. -/
def safeMouth (e : j.RecoveryWindow) (r : Rims j.s) (v a b t : Time) :=
  ∀ k dir, mouth (j:=j) r k dir → ∀ u w, b < w → w ≤ t →
    PhysicalRead j.A (Nineteen.place j.s e.y k) u w → e.planted r a u →
    let z := j.readControl (Nineteen.place j.s e.y k) u
    ((Control.cells z).center.age.on = 0 →
      Seventeen.moves (Control.pulseRead z) z.center.2.depth →
      Control.permitted z → z.center.2.raise = true) ∧
    (v+109*j.s.high < w → z.center.2.death.dying = true →
      z.center.2.death.wait.val = 1 → z.center.2.decaying = true →
      ¬Control.unsheltered (Control.cells z) dir)

/-- §17.2 → GTargets.recovery → Frontier.relight. The physical
boundary tests suffice for the whole retained exterior. The missing
inputs are the two local tests or recovery by an alternate band,
and the four other Opportunity conditions. End strikes remain open. -/
def MouthGoal : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i : ℕ} {v a b t : Time} {r : Rims j.s}, e.Urgent i v a b →
    funded j.s → 45 ≤ r.L → r.R+45 ≤ j.s.Q → e.contained r →
    t ≤ e.v → t ≤ b+100000*j.s.high → e.safeMouth r v a b t → e.planted r a t
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
