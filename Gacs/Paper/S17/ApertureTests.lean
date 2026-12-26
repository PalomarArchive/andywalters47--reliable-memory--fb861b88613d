module

public import Gacs.Paper.S17.ApertureFree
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

/-! §17.2. Project the tested rear row into an actual waiting donor. -/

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

/-- The row behind the last watched member lies on the retained exterior of a
middle opening, so its physical bond is an old one. -/
theorem far_row (f : funded j.s) (left : 0 < r.L) (right : r.R < j.s.Q)
    (cover : e.contained r) (turn : k < r.length)
    (date : t ∈ Set.Icc a e.v) (seen : e.planted r a t)
    (inner : (r.behind k delta:ℤ) ≠ endAddr j.s (!r.rightward)) :
    rearRow j.A e.y r k delta t := by
  obtain ⟨fits,deep⟩ := r.beyond turn inner
  have near₀ := r.enough turn (le_refl delta)
  have len := r.middle left right
  have cut := r.le
  have size : delta = 21 := rfl
  have g₀ : flank (j:=j) r (r.behind k delta) := by
    refine ⟨near₀,?_⟩
    unfold Rims.length at turn
    unfold Rims.behind at fits near₀ ⊢
    unfold Rims.addr at fits near₀ deep ⊢
    cases dir : r.rightward
    · simp only [dir,Bool.false_eq_true,ite_false] at fits near₀ ⊢; omega
    have d := deep dir
    simp only [dir,ite_true] at fits near₀ d ⊢; omega
  have g₁ : flank (j:=j) r (r.behind k (delta+1)) := by
    refine ⟨fits,?_⟩
    unfold Rims.length at turn
    unfold Rims.behind at fits near₀ ⊢
    unfold Rims.addr at fits near₀ deep ⊢
    cases dir : r.rightward
    · simp only [dir,Bool.false_eq_true,ite_false] at fits near₀ ⊢; omega
    have d := deep dir
    simp only [dir,ite_true] at fits near₀ d ⊢; omega
  have eq : near j.A (Nineteen.place j.s e.y (r.behind k delta)) (!r.rightward) =
      Nineteen.place j.s e.y (r.behind k (delta+1)) := by
    unfold Rims.behind
    cases dir : r.rightward
    · simp only [Bool.false_eq_true,ite_false,Bool.not_false]
      rw [← Nat.add_assoc]
      exact (j.pitch_next _ _).1
    have d := deep dir
    simp only [ite_true,Bool.not_true]
    have h : r.addr k - delta = r.addr k - (delta+1) + 1 := by omega
    rw [h]
    exact (j.pitch_next _ _).2
  have main := q.standing cover g₀ date seen
  have peer := q.standing cover g₁ date seen
  have there := peer.live _ ⟨date.1,le_rfl⟩
  rw [← eq] at peer
  have ne : ¬endCell (!r.rightward)
      (j.occupant (Nineteen.place j.s e.y (r.behind k delta)) t).toHead := by
    change ¬index (j.markAt (Nineteen.place j.s e.y (r.behind k delta)) t).toHead = _
    rw [index,q.still_at f g₀.1 main,Int.emod_eq_of_lt (by omega)
      (by change (r.behind k delta:ℤ) < j.s.Q; omega)]
    exact inner
  exact ⟨main.live _ ⟨date.1,le_rfl⟩,there,eq,q.bond f g₀.1 main peer ne⟩

/-- The marked exposure clock, both Dying observations, and
all checks in Waiting follow on a retained donor with true
rear rows. No donor eligibility or duty data are assumed. -/
theorem waiting_from_rear {u : Time}
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (left : 0 < r.L) (right : r.R < j.s.Q) (cover : e.contained r)
    (later : v+45490*j.s.high ≤ u) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r)) (short : j.warmEnd u r ≤ b+100000*j.s.high)
    (stay : Retained j.A e.y (purged j.A u) (j.warmEnd u r))
    (rise : ∀ n, lip (j:=j) r n → 150024 ≤ (stateRow j.r j.h e.y b n).age.on)
    (rear : ∀ k, k < r.length → workingAt j.A e.y r (purged j.A u) k →
      missingAt j.A e.y r (purged j.A u) k →
      ∀ t, rounds j.A (purged j.A u) k ≤ t → t ≤ rounds j.A (purged j.A u) (k+1) →
      ∀ n < delta, rearRow j.A e.y r k n t)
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
      exact q.gap_exposed f init big left right cover later last seen short stay rise
        h lost p e (rear l h act lost t p e)
    · intro i h act lost t l e n d
      exact rear i h act lost t l e n d
    intro i h _ _
    left
    intro t l e
    have stop : t ≤ j.warmEnd u r :=
      e.trans ((earlier j.A _ h).trans (after_rounds.trans le_self_add))
    have ut : purged j.A u ≤ t := le_self_add.trans l
    refine ⟨watch.checks _ (r.enough h le_rfl) _ ⟨ut,stop⟩,fun inner => ?_⟩
    have edge := (rear_lip (j:=j) left right h).1
    have bt := q.land.drySide.le.trans (le_self_add.trans (later.trans (le_self_add.trans ut)))
    have ab := (q.live edge.1 (cover _ edge.1 edge.2).2.1).first
    exact q.far_row f left right cover h ⟨ab.trans bt,stop.trans (last.trans q.room.le)⟩
      (fun n g w z => seen n g w ⟨z.1,z.2.trans stop⟩) inner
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
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
