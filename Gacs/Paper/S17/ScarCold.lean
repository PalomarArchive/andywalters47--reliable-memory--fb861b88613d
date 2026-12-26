module

public import Finish.On.PatchThaw
public import Gacs.Paper.S17.ScarGuard
public import Finish.RowOn
public import Finish.On.ShoulderLife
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

/-! §17.2. The first two post-hit dwells retain every old interior pitch after enough warm time. -/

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

/-- A complete ordinary column held with 21 pitches of sound
support on either side is thawed also at the last instant. -/
theorem SolidOn.thawed (q : j.SolidOn x a b)
    (on : inside j.s k Twelve.reach) (long : j.pinTime a Twelve.reach ≤ b) :
    (stateRow j.r j.h x b k).frozen.val = 0 := by
  have freed (r : Bool) :
      ¬shortPin r Twelve.reach (j.A.F (j.h (Nineteen.place j.s x k) b)).frozen := by
    have no := j.rear_empty (r:=r) (fun m => Nineteen.place j.s x (pitchSide k r m))
      long (fun m l => q.run (Nat.lt_of_succ_lt
        (around.inner on (pitchSide.around_center (k:=m) r l.le)).2))
      (fun _ l => pitchSide.reach on r l)
      (fun _ l _ d => (whole_stripOn on (q.row _ d)).sideBond on r l)
    simpa only [pitchSide,Nat.sub_zero,Nat.add_zero,ite_self] using no
  exact Stage.thaw (freed false) (freed true)

namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
include q

/-- The only exceptional protected pitches in the short collar
must already have a low doomed member, a nonzero pin and a nearly
spent thaw clock. This holds at any position in the old row. -/
theorem hidden_pin (on : k < j.s.Q) (ok : ¬e.scar k)
    (bt : b ≤ t) (time : t ≤ v+22*j.s.high)
    (lost : ¬member j.A (Nineteen.place j.s e.y k) t) :
    let z := j.cell (j.h (Nineteen.place j.s e.y k) b)
    (stateRow j.r j.h e.y b k).doomed = true ∧
    (stateRow j.r j.h e.y b k).age.on < 243 ∧
    (stateRow j.r j.h e.y b k).frozen.val ≠ 0 ∧ z.2.thawWait.val ≤ 65 := by
  exact (lost (q.no_loss on ok bt (time.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)))).elim
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
