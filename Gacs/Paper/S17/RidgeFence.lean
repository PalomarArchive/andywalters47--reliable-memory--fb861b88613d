module

public import Gacs.Paper.S17.FenceEscort
public import Gacs.Paper.S17.Ridge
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

/-! §17.2. Supply the exterior hypothesis with the held row in the rising service. -/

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

/-- Up to the attempted loss, every live letter in the outer
corridor must coincide with the held regular pitch below it.
This applies to all integer bases, not just aligned members. -/
theorem protected_border (f : funded j.s) (left : 45 ≤ r.L) (right : r.R+45 ≤ j.s.Q)
    (cover : e.contained r) (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t) :
    Seventeen.Fence.border j.A (e.opening r) e.y 45 (v+22*j.s.high) t := by
  intro x loc outside z date wrong
  obtain ⟨k,on,away,l,h⟩ := align_floor (near_inside left right loc) outside
  have early : a ≤ z := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (le_self_add.trans date.1)))
  have held := q.standing cover ⟨on,away⟩ ⟨early,date.2.trans (last.trans q.room.le)⟩
    (fun i g w d => seen i g w ⟨d.1,d.2.trans date.2⟩)
  have live : (j.A.F (j.A.h (Nineteen.place j.s e.y k) z)).kind.live := by
    rw [show (j.A.F _).kind = .member from held.live z ⟨early,le_rfl⟩];trivial
  have room := j.ground.regular.legal z _ _ (j.ground.letters _ live).1
    (j.ground.letters _ wrong.1).1
  dsimp only at room
  change x < Nineteen.place j.s e.y k+j.A.M.B at h
  have eq : x = Nineteen.place j.s e.y k := by omega
  subst x
  have name := q.still_at f on held
  apply wrong.2
  change e.y+(k:ℤ)*j.s.B -
    ((j.markAt (Nineteen.place j.s e.y k) z).addr.val % (j.s.Q:ℤ))*j.s.B = e.y
  rw [name,Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
