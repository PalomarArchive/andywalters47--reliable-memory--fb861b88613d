module

public import Finish.Tail
public import Gacs.Paper.S17.RidgeFlag
public import Gacs.Paper.S17.WholePin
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

/-! §17.2. Safety of the old ages and the normal rear load before a first loss. -/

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

/-- At the first threatened loss no old member can be in
the final Doomed interval, even if its Doomed bit is set. -/
theorem ridge_young (cover : e.contained r) (ext : flank (j:=j) r k)
    (date : t ∈ Set.Icc a e.v) (short : t ≤ b+100000*j.s.high)
    (seen : e.planted r a t) :
    (stateRow j.r j.h e.y t k).age.on + 4*j.s.Q < j.s.U := by
  rcases le_total t b with pre|late
  · have age := q.initial_age ⟨date.1,pre⟩ ext.1
    omega
  let y := Nineteen.place j.s e.y k
  have ab := (q.live ext.1 (cover _ ext.1 ext.2).2.1).first
  have all := q.standing cover ext date seen
  have run : MemberRun j.A y b t :=
    ⟨j.ground,late,fun _ h => all.live _ ⟨ab.trans h.1,h.2⟩,
      fun _ h => all.tests _ ⟨ab.trans h.1,h.2⟩⟩
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have ticks := short_grid g run (limits j.s).2.2.2.2 short
  let age (i : ℕ) := (j.A.F (j.h y (g.date i))).age
  have up (i : ℕ) (l : i ≤ g.n) : (age i).on ≤ (age 0).on+i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have m : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step run g l
      have lt : (age (i+1)).on < j.s.U-1 :=
        (seen _ ext _ ⟨ab.trans (g.point l).1,(g.point l).2.1⟩).2
      have h := (on_upper m).resolve_right (fun q => lt.ne q.2)
      omega
  have end' := up g.n le_rfl
  simp only [age,g.first,g.last] at end'
  change (stateRow j.r j.h e.y t k).age.on ≤ (stateRow j.r j.h e.y b k).age.on+g.n at end'
  have start := q.initial_age ⟨ab,le_rfl⟩ ext.1
  have := q.core.size
  omega

/-- An undamaged pitch that has continued to live still has nearly its whole budget of calls before a mark on it
could be in the last 2Q ages. -/
theorem ridge_room (cover : e.contained r) (ext : flank (j:=j) r k)
    (date : t ∈ Set.Icc a e.v) (short : t ≤ b+100000*j.s.high) (seen : e.planted r a t) :
    j.s.Q ≤ tailRoom (stateRow j.r j.h e.y t k)+150002 := by
  have base (w : Time) (h : w ∈ Set.Icc a b) : j.s.Q ≤ tailRoom (stateRow j.r j.h e.y w k) :=
    serene.tail ((q.land.base w h).1.2.2 k ext.1).1.2 (q.initial_age h ext.1)
  rcases le_total t b with pre|late
  · exact (base t ⟨date.1,pre⟩).trans (Nat.le_add_right _ _)
  have ab := (q.live ext.1 (cover _ ext.1 ext.2).2.1).first
  have run := (q.standing cover ext date seen).during ab late le_rfl
  have go := tail_run (n:=0) run short (base b ⟨ab,le_rfl⟩)
  rw [Nat.zero_add] at go
  exact go

/-- **No undamaged pitch is marked in the last 2Q ages.** -/
theorem ridge_dry (cover : e.contained r) (ext : flank (j:=j) r k)
    (date : t ∈ Set.Icc a e.v) (short : t ≤ b+100000*j.s.high) (seen : e.planted r a t)
    (mark : (stateRow j.r j.h e.y t k).doomed = true) :
    (stateRow j.r j.h e.y t k).age.val+2*j.s.Q < j.s.U :=
  tail_dry (q.ridge_room cover ext date short seen) (show 150002 < j.s.Q by have := q.core.size; omega) mark

/-- A late strike cannot observe positive load anywhere
on a protected interior rear that has continued to live. -/
theorem ridge_zero (cover : e.contained r) (ext : flank (j:=j) r k)
    (date : t ∈ Set.Icc a e.v) (seen : e.planted r a t)
    (late : e.u+800000000020*j.s.high ≤ v) (inset : recessed j.s 44 k) :
    (j.fields.repair (j.h (Nineteen.place j.s e.y k) t)).healing.val = 0 := by
  have run := q.standing cover ext date seen
  have old := e.pre_reset q.land q.prefixRow late inset
    ⟨le_rfl,le_self_add.trans q.land.near.le⟩
  exact Nat.eq_zero_of_le_zero ((run.falls j.clearClock).trans old.1.le)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
