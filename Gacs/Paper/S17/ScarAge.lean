module

public import Gacs.Paper.S17.ScarArea
public import Gacs.Paper.S17.Escrow
public import Gacs.Paper.S17.DieBudget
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

/-! §17.2. The pre-incident domain is inside the stipulated age range on every member. -/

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
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
include q

/-- Extend the clock reserve two dwells earlier when the landing
overlaps the actual capture. -/
theorem pre_end (date : t ∈ Set.Icc a (v+60000000*j.s.high)) :
    j.beforeEndOn e.y i t := by
  rcases le_total t e.u with old|now
  · exact q.first.young i q.core t old
      ((q.land.starts.trans (q.land.near.ge.trans (add_le_add_left date.1 _))).trans (add_le_add_right two_settle t))
  exact q.safeAge t ⟨now,date.2⟩

/-- All clocks in each genuine pre-strike row are at least five Q
below Finish. In particular this holds for every doomed member. -/
theorem initial_age (date : t ∈ Set.Icc a b) (g : k < j.s.Q) :
    (stateRow j.r j.h e.y t k).age.on + 5*j.s.Q < j.s.U := by
  have stop := q.land.drySide.le.trans (le_self_add (a:=v) (b:=60000000*j.s.high))
  have early := q.pre_end ⟨date.1,date.2.trans stop⟩
  have on := Nat.lt_of_succ_lt q.core.inner.2
  have spread := pitch_distanceOn (n:=j.s.Q) (q.land.base _ date).1.2.1 on k g
    (by omega) (by omega)
  unfold beforeEndOn at early
  omega

/-- An island hitting the charged observation rectangle but none of
the actual service tests does not need a Purge argument at all. -/
theorem no_scar (f : funded j.s) (none : ∀ k < j.s.Q, ¬e.scar k) : e.lit v := by
  let t := v+60000000*j.s.high
  have safe : j.pitchGuard e.y a t := by
    intro k g w h
    exact e.outside_scar g (q.land.starts.trans
      (q.land.near.ge.trans (add_le_add_left h.1 _))) (h.2.trans q.room.le) (none k g)
  have old : j.warmRowOn e.y a t := by
    intro w h pre
    exact (q.land.base w ⟨h.1,pre.le.trans q.land.near.le⟩).1
  have length : v+200*j.s.high+2*j.s.high ≤ t := by
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have first := (le_self_add.trans q.land.near.le).trans q.land.drySide.le
  have all (w) (h : w ∈ Set.Icc a t) := j.whole_untilOn f q.core.inner old safe
    (fun _ g => (q.pre_end ⟨g.1,g.2.le⟩).below) h
  refine ⟨v+200*j.s.high,le_rfl,length,fun w h =>
    (all w ⟨first.trans (le_self_add.trans h.1),h.2.le.trans length⟩).whole,
    .inl (q.framed (T:=t) ⟨0,0,le_rfl,by omega,by omega,by omega⟩ (fun k on _ => none k on)
      (fun k on _ w h => ((all w h).whole.2.2 k on).2) (le_self_add.trans length))⟩
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
