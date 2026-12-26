module

public import Gacs.Paper.S17.Relight.BandMouthGoal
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

/-! §17.2. The age check in MouthGoal. -/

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


open Control

/-- A read that corrects forward at zero cannot run the ordinary
clock up faster than one age. Away from zero either sign is allowed. -/
theorem forward_price {c : Ten.Input (Control.S j.s)} {z : Control.D j.s}
    (read : Control.Follows c z)
    (old : c.center.2.kind = .member) (live : z.kind = .member)
    (aim : (cells c).center.age.on = 0 →
      Seventeen.moves (pulseRead c) c.center.2.depth → permitted c → c.center.2.raise = true) :
    z.core.val.age.on ≤ c.center.2.core.val.age.on+1 := by
  rcases on_upper (j.unit_on read old live) with upper|back
  · exact upper
  have wrong := (cut_offset (x:=z.repair.age.shown) (y:=(cells c).center.age.shown) back.2 back.1).2
  rw [shown_offset] at wrong
  change offset (cells c).center.age z.repair.age = -1 at wrong
  have here : (cells c).center.age.on = 0 := back.1
  have living : z.kind.live := by rw [live];trivial
  have was : c.center.2.kind.live := by rw [old];trivial
  have eq := congrArg Head.age (read.head living.1)
  rcases (read.survivor was living).2 with ⟨_,g⟩|⟨cut,_,g⟩
  · rw [g] at eq
    change z.repair.age = ageOut c at eq
    rw [eq,ageOut] at wrong
    split at wrong
    · rw [rephase] at wrong
      split at wrong
      · rename_i moves
        split at wrong
        · rename_i go
          rw [adjusted,aim here moves go] at wrong
          exact False.elim (by revert wrong; decide)
        rw [(offset_zero _ _).mpr rfl] at wrong
        omega
      rw [(offset_zero _ _).mpr rfl] at wrong
      omega
    rw [movement,marchStep_eq] at wrong
    have inc := (march_amount (cells c) c.center.2.marchWait).2.1
    exact False.elim ((not_le.mpr (show (-1:ℤ) < 0 by decide)) (wrong ▸ inc))
  rw [g] at eq
  change z.repair.age = zeroAge j.s at eq
  have one := (cut_offset (x:=(cells c).center.age) (y:=zeroAge j.s) cut.1 rfl).1
  rw [eq] at wrong
  exact False.elim (by have := one.symm.trans wrong; revert this; decide)
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
