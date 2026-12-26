module

public import Gacs.Paper.S17.Relight.BandPeer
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

/-! §17.2. Physical turns for BandGoal at every age. -/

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

/-- Each physically missing target exposes the donor once the
post-strike period has cleared and the rear is present. -/
theorem band_open {u : Time}
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (later : v+45490*j.s.high ≤ u) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (stay : Retained j.A e.y (purged j.A u) (j.warmEnd u r))
    (turn : k < r.length) (gone : missingAt j.A e.y r (purged j.A u) k)
    (early : rounds j.A (purged j.A u) k ≤ t)
    (late : t ≤ rounds j.A (purged j.A u) (k+1))
    (rear : ∀ n < delta, rearRow j.A e.y r k n t) :
    ¬paired (repairCells (localView j.portal j.h (r.point j.A e.y k) t)) r.rightward := by
  have on := r.on_grid turn
  have ut : purged j.A u ≤ t := le_self_add.trans early
  have stop : t ≤ j.warmEnd u r :=
    late.trans ((earlier j.A _ turn).trans (after_rounds.trans le_self_add))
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
  have result := actual_peer (j:= !r.rightward)
    (safe _ (hi.2.1.trans_le r.inside)) j.ground (j.protocol f).table ut stop age
  have neighbor : near j.A (r.point j.A e.y (k+1)) (!r.rightward) = r.point j.A e.y k :=
    r.neighbor j.A e.y turn
  rw [show Seventeen.baseAt j.A e.y (r.addr (k+1)) = r.point j.A e.y (k+1) by rfl,
      neighbor,Bool.not_not] at result
  exact gone t early late (result alive (fun w => law.2 (.inl ⟨alive,w⟩)) support)

/-- Deduce the service wait from the retained row and its rear
without an age floor on the exterior. -/
theorem band_wait_gen {u : Time}
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (later : v+45490*j.s.high ≤ u) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (stay : Retained j.A e.y (purged j.A u) (j.warmEnd u r))
    (rear : ∀ k, k < r.length → workingAt j.A e.y r (purged j.A u) k →
      missingAt j.A e.y r (purged j.A u) k →
      ∀ t, rounds j.A (purged j.A u) k ≤ t → t ≤ rounds j.A (purged j.A u) (k+1) →
      ∀ n < delta, rearRow j.A e.y r k n t)
    (far : ∀ k, k < r.length → workingAt j.A e.y r (purged j.A u) k →
      missingAt j.A e.y r (purged j.A u) k →
      (∀ t, rounds j.A (purged j.A u) k ≤ t → t ≤ rounds j.A (purged j.A u) (k+1) →
        (r.behind k delta:ℤ) ≠ endAddr j.s (!r.rightward) → rearRow j.A e.y r k delta t) ∨
      ∀ t, rounds j.A (purged j.A u) k ≤ t → t ≤ rounds j.A (purged j.A u) (k+1) →
        delta < ((j.portal.repair (j.h (r.point j.A e.y k) t)).depth (!r.rightward)).val)
    (turn : k < r.length) (active : workingAt j.A e.y r (purged j.A u) k)
    (gone : missingAt j.A e.y r (purged j.A u) k) :
    Seventeen.Waiting (A:=j.A) j.portal (r.point j.A e.y k) r.rightward
      (preparedAt j.A (purged j.A u) k) (testedUntil j.A (purged j.A u) k) := by
  have watch := watch_attempt q.hit q.room (le_self_add.trans later) last
  have duty : DutyLine j.fields j.portal e.y r (purged j.A u) (j.warmEnd u r) := by
    refine ⟨j.ground,j.protocol f,Control.releaseDelay,j.clearClock,actualLives j,stay,
      after_rounds.trans le_self_add,fun _ => rfl,?_,?_,?_,?_⟩
    · intro l h n d t p t₀
      exact watch.checks _ (r.enough h d.le) _
        ⟨le_self_add.trans p,t₀.trans ((earlier j.A _ h).trans (after_rounds.trans le_self_add))⟩
    · intro l h act lost t p e
      exact q.band_open f init big later last stay
        h lost p e (rear l h act lost t p e)
    · intro i h act lost t l e n d
      exact rear i h act lost t l e n d
    intro i h act lost
    rcases far i h act lost with row|known
    · left
      intro t l e
      exact ⟨watch.checks _ (r.enough h le_rfl) _
        ⟨le_self_add.trans l,e.trans ((earlier j.A _ h).trans (after_rounds.trans le_self_add))⟩,
        row t l e⟩
    exact .inr known
  have within (t : Time) (l : preparedAt j.A (purged j.A u) k ≤ t)
      (e : t ≤ testedUntil j.A (purged j.A u) k) :=
    turn_range j.A (purged j.A u) k l e
  refine ⟨duty.offer_paid turn active gone,?_,?_,?_,?_,?_⟩
  · intro t l e
    refine duty.deep turn active gone j.writesFace (le_trans ?_ l)
      (within t (le_self_add.trans l) e).2
    rw [preparedAt]
    gcongr
    norm_num
  · exact fun t l e => (duty.rear_seen turn active gone (within t l e).1 (within t l e).2).1
  · exact fun t l e => (duty.rear_seen turn active gone (within t l e).1 (within t l e).2).2
  · exact fun _ l e => duty.unpaired turn active gone (le_self_add.trans l)
      (by rw [advance_clock];exact e.trans le_self_add)
  intro b l e
  exact duty.safe_late turn active gone (actualFast j) (actualStrict j).watch
    (actualReset j) j.writesFace l e

/-- `band_wait_gen` with the row behind the last watched member at every turn. -/
theorem band_wait {u : Time}
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (later : v+45490*j.s.high ≤ u) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (stay : Retained j.A e.y (purged j.A u) (j.warmEnd u r))
    (rear : ∀ k, k < r.length → workingAt j.A e.y r (purged j.A u) k →
      missingAt j.A e.y r (purged j.A u) k →
      ∀ t, rounds j.A (purged j.A u) k ≤ t → t ≤ rounds j.A (purged j.A u) (k+1) →
      ∀ n < delta, rearRow j.A e.y r k n t)
    (far : ∀ k, k < r.length →
      ∀ t, rounds j.A (purged j.A u) k ≤ t → t ≤ rounds j.A (purged j.A u) (k+1) →
      (r.behind k delta:ℤ) ≠ endAddr j.s (!r.rightward) → rearRow j.A e.y r k delta t)
    (turn : k < r.length) (active : workingAt j.A e.y r (purged j.A u) k)
    (gone : missingAt j.A e.y r (purged j.A u) k) :
    Seventeen.Waiting (A:=j.A) j.portal (r.point j.A e.y k) r.rightward
      (preparedAt j.A (purged j.A u) k) (testedUntil j.A (purged j.A u) k) :=
  q.band_wait_gen f init big later last stay rear (fun k h _ _ => .inl (far k h)) turn active gone
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
