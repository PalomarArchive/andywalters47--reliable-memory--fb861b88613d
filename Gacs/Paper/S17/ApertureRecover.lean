module

public import Gacs.Paper.S17.ApertureHistory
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

/-! §17.2 to §20.2. One actual measured service suffices in the interior; the old members need not form exactly two pieces. -/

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
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q


/-- From just the remaining local service tasks, reconstruct the
two ordinary dwells using actual grants, steady exteriors and
one clock seam per connected opening. This branch pays for the
late age-clearance sweep and makes no shoulder assumptions. -/
theorem served (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Rising r v b) (work : e.Service r v a b (v+45490*j.s.high)) :
    e.lit v := by
  let u := v+45490*j.s.high
  have l : 0 < r.L := lt_of_lt_of_le (by decide) shape.L
  have h : r.R < j.s.Q := by have := shape.R; omega
  have low : 45 ≤ r.L := le_trans (by decide) shape.L
  have high : r.R+45 ≤ j.s.Q := by have := shape.R; omega
  obtain ⟨short,last⟩ := q.middle_dates l h
  have seen := q.held_by_edge f shape short last work.edge
  have later : v ≤ u := le_self_add
  have watch := watch_attempt q.hit q.room later last
  have stays := fun k l h => fun (w : Time) s e m (z : Time) next end' =>
    retained_inside watch work.interior (k:=k) (v:=w) (t:=z) l h s e m next end'
  have kept := q.ridge_held f low high shape.cover later last seen stays
  have front := q.ridge_front f low high shape.cover later last seen stays
    (fun _ i r m => q.waiting_from_rear f init big l h shape.cover le_rfl last
      seen short kept shape.rise work.rear i r m) work.requests
  exact q.crossed_lit f init big l h shape.cover le_rfl last short seen front work.meet
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
