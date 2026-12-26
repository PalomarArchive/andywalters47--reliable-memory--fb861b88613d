module

public import Gacs.Paper.S17.GuardDonor
public import Gacs.Paper.S17.DeepTip

/-! 17.2 → Waiting.safe. Derive the actual five donor checks at exactly the times used by Shoulder.offers. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

namespace DutyLine
variable {portal : Portal s A.M} (k : DutyLine f portal o rim a d)
    (turn : i < rim.length) (ready : workingAt A o rim a i) (gap : missingAt A o rim a i)
include k turn ready

include gap
/-- At the first read needed for an advertised offer, the two
deaths on which it depends have both been cleared. The rear line lends
its depth from two periods after the round boundary, the 42-period
depth test follows, and the front reset then costs two more periods. -/
theorem safe_late (fast : priorityKill f w) (watch : liveWatch A)
    (reset : resetsTip f) (write : WritesFace portal)
    (l : preparedAt A a i + 42*A.M.P.upper ≤ b) (e : b ≤ testedUntil A a i) :
    let y := f.repair (A.h (rim.point A o i) b)
    y.healing.val < healSpan ∧ y.decaying = false ∧
      ¬(y.doomed = true ∧ s.U - 2*s.Q < y.age.val) ∧
      y.dying.self = false ∧ y.dying.side (!rim.rightward) = false := by
  have first : preparedAt A a i ≤ b := le_self_add.trans l
  have late := (turn_range A a i first e).2
  have start : rounds A a i + A.M.P.upper ≤ b := by
    exact (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time)≤4)) _).trans first
  obtain ⟨h₀,dead,old⟩ := k.donor turn ready gap fast start e
  refine ⟨h₀,dead,old,?_,?_⟩
  · rw [f.actor]
    have room : rounds A a i + 2*A.M.P.upper + 42*A.M.P.upper + 2*A.M.P.upper ≤ b := by
      refine le_trans (le_of_eq ?_) l
      rw [preparedAt]
      ring
    have run := k.member_life turn ready
    obtain ⟨u,au,ub,back,res⟩ := face_read run.run
      ((le_self_add.trans le_self_add).trans room) late
    have mature : rounds A a i + 2*A.M.P.upper + 42*A.M.P.upper ≤ u :=
      le_of_add_le_add_right (room.trans back.le)
    have read := ub.trans late
    have depth := k.deep turn ready gap write mature read
    change delta < ((portal.repair _).toActor.depth _).val at depth
    rw [k.actor] at depth
    have one : A.M.P.upper ≤ 2*A.M.P.upper := le_mul_of_one_le_left zero_le (by norm_num)
    have ok := k.donor turn ready gap fast
      (((add_le_add_right one _).trans le_self_add).trans mature)
      (ub.trans e)
    apply reset _ _ _ res (run.live _ ⟨au.trans ub,late⟩) (run.live _ ⟨au,read⟩) _
      (k.rear_pair turn ready gap au read).1 depth ok.2.1
    rw [←f.actor]
    exact ok.2.2
  rw [f.actor]
  exact k.rear_clear turn ready gap watch first e

end DutyLine

end
end Gacs.Paper.Seventeen
