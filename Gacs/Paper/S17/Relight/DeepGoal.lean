module

public import Gacs.Paper.S17.Relight.ChargeUse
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

/-! §17.2. Remove all retirement and late Purge charges for mature interior strikes. -/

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



/-- The time is one low-age propagation window from the first
capture. Each end has a clear run long enough for every possible
lower switch in the full recovery budget. -/
structure Deep (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) : Prop extends e.Lane r where
  left : 90000097 ≤ r.L
  right : r.R+90000097 ≤ j.s.Q
  old : e.u + (66*j.s.Q+66:Time)*j.s.high ≤ v

/-- At a genuine departure a facing member is exposed and both
phases of its death have been paid. No off-face loss qualifies. -/
def hotFace (e : j.RecoveryWindow) (r : Rims j.s) (v a t : Time) :=
  ∃ k dir, mouth (j:=j) r k dir ∧ ∃ w ∈ Set.Ioc (v+109*j.s.high) t,
    let y := Nineteen.place j.s e.y k
    switch j.A.h y w ∧ ¬member j.A y w ∧
    ∃ u, a+42*j.s.high ≤ u ∧ e.exterior r a u ∧ PhysicalRead j.A y u w ∧
      let c := j.readControl y u
      c.center.2.death.dying = true ∧ c.center.2.death.wait.val = 1 ∧
      c.center.2.decaying = true ∧ Control.unsheltered (Control.cells c) dir

/-- Deep interior portion of GTargets.continuity → relight.
The claimed protection is for every position and date through
the full deadline, for arbitrary stored decisions and age writes.
The open cases are a paid hot loss on one of two faces, actual
interior member death after clearance, and non-deep incidents. -/
def DeepGoal : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i : ℕ} {v a b u : Time} {r : Rims j.s},
    e.Urgent i v a b → funded j.s → j.startBirth → 400000000 ≤ p.plan.R →
    e.Deep r v → v+45490*j.s.high ≤ u → chargedEnd j u ≤ v+60000000*j.s.high →
    ¬e.hotFace r v a (chargedEnd j u) →
    Chain.stays j e.y r (purged j.A u) (chargedEnd j u) → e.lit v
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
