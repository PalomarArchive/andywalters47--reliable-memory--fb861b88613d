module

public import Gacs.Paper.S17.Relight.ScarLocate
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

/-! §17.2. The front needs no rival hypothesis unless it straddles one particular central address. -/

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


namespace Urgent
variable (q : e.Urgent i v a b)
include q

variable {r : Rims j.s}

theorem bids_no_loss {u : Time}
    (f : funded j.s)
    (left : 45 ≤ r.L) (right : r.R+45 ≤ j.s.Q) (cover : e.contained r) (later : v+45490*j.s.high ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (stable : ¬Chain.LostBid j e.y r (purged j.A u) (j.warmEnd u r)) :
    e.issuing r u := by
  have vu : v ≤ u := le_self_add.trans later
  have w := (q.fence f left right cover).through last
  have border := q.protected_border f left right cover last seen
  have early : v+22*j.s.high+5632*j.s.high ≤ purged j.A u := by
    change v+22*j.s.high+5632*j.s.high ≤ u+5700*j.s.high
    rw [add_assoc,←add_mul]
    exact add_le_add vu (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  dsimp only [issuing,validRival]
  intro n turn lost y near t first stop wait way occ wish
  rw [way] at near occ wish
  by_contra gone
  rw [way] at gone
  obtain ⟨z,lt,ht,read,bid,lostNow⟩ := changed_rival wait.1 occ wish gone
  have ok := r.motion turn
  have late : purged j.A u+2*j.s.high ≤ t :=
    (add_le_add le_self_add
      (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le)).trans first
  have no := lost t (le_self_add.trans first)
    (stop.trans (le_self_add.trans (advance_clock j.A _ n).symm.le))
  refine stable (Chain.locate_rival w border early way ok.1 ok.2.1 no late
    (stop.trans (service_time (u:=u) turn).2) ?_ ?_ read bid lostNow)
  · change r.point j.A e.y (n+1) < z
    simp only [Seventeen.strip,ite_true] at near
    omega
  change z < r.point j.A e.y (n+1)+3*j.M.B
  simp only [Seventeen.strip,ite_true] at near
  omega
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
