module

public import Gacs.Paper.S17.ApertureImmune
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

/-! §17.2. Exclude both kinds of fatal reads of newly repaired members on a retained prefix. -/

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
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}

variable (g : StripOn j x r a b) (lo : r.L ≤ k) (hi : k < r.R)
include g lo hi

/-- On the actual physical tape these are precisely the fatal
reads of a member tested by noInterruption. -/
def safeRead (j : Stage p d) (x : ℤ) (b : Time) :=
  let h := j.readControl x b
  ¬(Control.ending h ∧ (Control.cells h).center.doomed = true) ∧
    ¬(h.center.2.death.dying = true ∧ h.center.2.death.wait.val = 1 ∧
      (Control.purgeHere h ∨ Control.marksKill h))

/-- Neither candidate can occur. At its last active charge the
member is away from Finish and has a permanent pair on
the very side allegedly exposed at this read. -/
theorem StripOn.safe (f : funded j.s) (walls : zeros j x r a b) (lips : mature j x r a b)
    (start : a ≤ b) (short : b ≤ a+100000*j.s.high)
    (live : member j.A (Seventeen.baseAt j.A x k) b) :
    safeRead j (Seventeen.baseAt j.A x k) b := by
  constructor
  · intro h
    have bad : (stateRow j.r j.h x b k).age.val = j.s.U-1 := h.1.1
    have := g.dry lo hi f start le_rfl live h.2
    have l := g.L
    have h := g.R
    omega
  intro h
  obtain ⟨mark,dir,gap⟩ := g.hot lo hi f start live h
  obtain ⟨t,time,mem,quiet⟩ := g.calm lo hi f walls start short live mark
  exact gap.2.1 (g.immune lo hi f lips time.1 time.2.le mem quiet dir)
end Chain
end Stage

end
end Gacs.Paper.Frontier
