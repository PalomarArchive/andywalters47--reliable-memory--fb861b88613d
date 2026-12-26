module

public import Gacs.Paper.S17.Relight.DeepGoal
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

/-! §17.2. Reserve through the last physically allowed call. -/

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

/-- Consecutive exterior positions on the same side remain a joint
at every tested date, including the actual purge date. -/
theorem live_joint (f : funded j.s) (cover : e.contained r)
    (on : k+1 < j.s.Q) (outside : k+1 < r.L ∨ r.R ≤ k)
    (date : t ∈ Set.Icc a e.v) (seen : e.exterior r a t) :
    joint j.A e.y t k := by
  have l : flank (j:=j) r k := ⟨by omega,by omega⟩
  have h : flank (j:=j) r (k+1) := ⟨on,by omega⟩
  have main := q.standing_life cover l date seen
  have peer := q.standing_life cover h date seen
  rw [← (j.pitch_next e.y k).1] at peer
  have ne : ¬endCell true (j.occupant (Nineteen.place j.s e.y k) t).toHead := by
    change ¬index (j.markAt (Nineteen.place j.s e.y k) t).toHead = (j.s.Q:ℤ)-1
    rw [index,q.still_at f l.1 main,Int.emod_eq_of_lt (by omega)
      (by change (k:ℤ) < j.s.Q; omega)]
    omega
  have jnt := q.bond f l.1 main peer ne
  unfold Gap15.neighborsAt at jnt
  rw [(j.pitch_next e.y k).1] at jnt
  exact jnt


/-- Any departure for a late retirement or late Purge must come
from a pitch which already had Doomed at a very young starting age.
This bound allows arbitrary writes of the program's result register. -/
theorem initial_doom (cover : e.contained r) (ext : flank (j:=j) r k)
    (later : b ≤ t) (short : t ≤ v+60000000*j.s.high) (seen : e.exterior r a t)
    (dead : (stateRow j.r j.h e.y t k).doomed = true)
    (old : j.s.U-2*j.s.Q < (stateRow j.r j.h e.y t k).age.val) :
    (stateRow j.r j.h e.y b k).doomed = true ∧
    (stateRow j.r j.h e.y b k).age.on < 90000033 := by
  have late := later
  have date : t ∈ Set.Icc a e.v :=
    ⟨(le_self_add.trans q.land.near.le).trans later,short.trans q.room.le⟩
  let y := Nineteen.place j.s e.y k
  have ab := (q.live ext.1 (cover _ ext.1 ext.2).2.1).first
  have all := q.standing_life cover ext date seen
  have run : MemberRun j.A y b t :=
    ⟨j.ground,late,fun _ h => all.live _ ⟨ab.trans h.1,h.2⟩,
      fun _ h => all.tests _ ⟨ab.trans h.1,h.2⟩⟩
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have span : t ≤ b+60000020*j.s.high := by
    have h := short.trans (add_le_add_left q.land.room _)
    rw [add_assoc,←add_mul,show (20:Time)+60000000=60000020 by norm_num] at h
    exact h
  have ticks := full_grid g run (limits j.s).2.2.2.2 span
  have cost := j.spent_run run g (fun z => doomRoom z.core.val) doom_paid
  change doomRoom (stateRow j.r j.h e.y b k) ≤ doomRoom (stateRow j.r j.h e.y t k) + g.n at cost
  apply q.low_doom ext.1 (by have := q.core.size; omega)
  have zero : doomRoom (stateRow j.r j.h e.y t k) = 0 := by
    rw [doomRoom,ite_eq_left dead]
    change min j.s.Q (min _ (j.s.U-2*j.s.Q-(stateRow j.r j.h e.y t k).age.val)) = 0
    rw [Nat.sub_eq_zero_of_le old.le]
    simp
  rw [zero] at cost
  omega
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
