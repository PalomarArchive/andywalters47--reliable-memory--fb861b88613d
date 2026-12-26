module

public import Gacs.Paper.S17.ApertureRear
public import Gacs.Paper.S17.LateTip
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

/-! §17.2. Eliminate a crossing at the donor solely from the rear and the two settled age margins. -/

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


/-- A true gap has no sibling facing the donor. On this late rising
branch the rear trace supplies the necessary exclusion of the last
age. The missing pitch's own age follows from the general clearance. -/
theorem gap_exposed {u : Time}
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (left : 0 < r.L) (right : r.R < j.s.Q) (cover : e.contained r)
    (later : v+45490*j.s.high ≤ u) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r)) (short : j.warmEnd u r ≤ b+100000*j.s.high)
    (stay : Retained j.A e.y (purged j.A u) (j.warmEnd u r))
    (rise : ∀ n, lip (j:=j) r n → 150024 ≤ (stateRow j.r j.h e.y b n).age.on)
    (turn : k < r.length) (gone : missingAt j.A e.y r (purged j.A u) k)
    (early : rounds j.A (purged j.A u) k ≤ t)
    (late : t ≤ rounds j.A (purged j.A u) (k+1))
    (rear : ∀ n < delta, rearRow j.A e.y r k n t) :
    ¬paired (repairCells (localView j.portal j.h (r.point j.A e.y k) t)) r.rightward := by
  have open₀ := rear_lip (j:=j) left right turn
  have edge := open₀.1
  have on := r.on_grid turn
  have ut : purged j.A u ≤ t := le_self_add.trans early
  have stop : t ≤ j.warmEnd u r :=
    late.trans ((earlier j.A _ turn).trans (after_rounds.trans le_self_add))
  have bt := q.land.drySide.le.trans (le_self_add.trans (later.trans (le_self_add.trans ut)))
  have d := cover _ edge.1 edge.2
  have ab := (q.live edge.1 d.2.1).first
  have date := And.intro (ab.trans bt) (stop.trans (last.trans q.room.le))
  have past : e.planted r a t := fun n g w h => seen n g w ⟨h.1,h.2.trans stop⟩
  have c := q.standing cover edge date past
  have low := q.above_delta edge.1 d.2.1 (c.during ab bt le_rfl)
    (stop.trans short) (rise _ open₀)
  have high := q.ridge_young cover edge date (stop.trans short) past
  have enough := q.core.size
  have bound := rear_bound left right turn rear (by unfold delta;omega) low
  intro paired₀
  have alive : member j.A (r.point j.A e.y k) t := by
    have a₀ := (rear 0 (by decide)).1
    rw [show r.behind k 0 = r.addr k by simp [Rims.behind]] at a₀
    exact a₀
  have law := r.can_aim turn (atCell j.A ⟨r.point j.A e.y k,t⟩)
    (stay.aligned _ on t ut stop alive) alive
  have support := portal_pair (A:=j.A) (fun _ => rfl) paired₀
  unfold Gap15.neighborsAt at support
  rw [r.aimed j.A e.y turn] at support
  have safe := watch_attempt q.hit q.room (le_self_add.trans later) last
  have hi := r.motion turn
  have age := q.paid_age f init big later last _ hi.1 hi.2.1
  have result := at_member (j:= !r.rightward)
    (safe _ (hi.2.1.trans_le r.inside)) j.ground (j.protocol f).table ut stop age
  have neighbor : near j.A (r.point j.A e.y (k+1)) (!r.rightward) = r.point j.A e.y k :=
    r.neighbor j.A e.y turn
  rw [show Seventeen.baseAt j.A e.y (r.addr (k+1)) = r.point j.A e.y (k+1) by rfl,
      neighbor,Bool.not_not] at result
  exact gone t early late (result alive (fun w => law.2 (.inl ⟨alive,w⟩)) support)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
