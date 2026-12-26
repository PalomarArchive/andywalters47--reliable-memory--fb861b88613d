module

public import Gacs.Paper.S17.RidgeBond
public import Gacs.Paper.S17.RidgeFence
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

/-! §17.2. Localizing the remaining retention input to the opening. -/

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

/-- Retention requires a true survival test only for members inside
the opening and the two exterior faces. Interior address errors,
including ones just created, are charged against Purge. -/
theorem ridge_held (f : funded j.s) (left : 45 ≤ r.L) (right : r.R+45 ≤ j.s.Q)
    (cover : e.contained r)
    {u : Time} (later : v ≤ u)
    (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t)
    (inside : ∀ n, r.L ≤ n → n < r.R →
      ∀ c, purged j.A u ≤ c → c ≤ t → member j.A (Seventeen.baseAt j.A e.y n) c →
      ∀ h, c ≤ h → h ≤ t → member j.A (Seventeen.baseAt j.A e.y n) h) :
    Retained j.A e.y (purged j.A u) t := by
  have lo : a ≤ purged j.A u := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (later.trans le_self_add)))
  have early : v+22*j.s.high+5632*j.A.M.P.upper ≤ purged j.A u := by
    change v+22*j.s.high+5632*j.s.high ≤ u+5700*j.s.high
    rw [add_assoc,←add_mul]
    exact add_le_add later (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  constructor
  · intro n on c start stop live h ch ht
    by_cases out : n < r.L ∨ r.R ≤ n
    · exact (seen _ ⟨on,out⟩ h ⟨lo.trans (start.trans ch),ht⟩).1
    exact inside n (by omega) (by omega) c start stop live h ch ht
  intro n on h start ht live
  by_cases out : n < r.L ∨ r.R ≤ n
  · exact q.still_at f on (q.standing cover ⟨on,out⟩
      ⟨lo.trans start,ht.trans (last.trans q.room.le)⟩
      (fun z g c d => seen z g c ⟨d.1,d.2.trans ht⟩))
  have F := q.fence f left right cover
  have border := q.protected_border f left right cover last seen
  exact (F.through last).indexed (.inr border) (actualPurge j)
    (Seventeen.Fence.near_charged (f:=j.fields) (by decide)
      (Seventeen.baseAt j.A e.y n) (in_opening (by omega) (by omega))
      (by simp) h) (early.trans start) ht live
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
