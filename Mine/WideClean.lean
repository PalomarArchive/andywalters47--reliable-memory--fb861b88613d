module

public import Mine.ColdCapture
public import Mine.FrameDates
public import Gacs.Paper.Frontier.Initial
public import Finish.RowOn
public import Finish.On.ShoulderLife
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
public import Finish.Opening

/-! The whole captured row is unloaded, unmarked and holds full mark timers up to 3.5 dwells before the
first hit, for every strike, also one that follows the capture at once. This uses the long settled wait in
the definition of a capture. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k : ℕ} {v a b t X : Time}
namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- A capture cannot fall inside the first settling wait: at date zero every site is dormant. -/
theorem settled_first (first : e.Opening) : settleSpan j.s ≤ e.u :=
  first.started

theorem Urgent.tidy (q : e.Urgent i v a b) (f : funded j.s) (c : Calendar e v b X)
    (wide : 900000000000 ≤ j.s.Q) (on : k < j.s.Q) (date : X ≤ t+2*j.s.high) (stop : t ≤ X) :
    j.standby e.y k t := by
  have H := high_pos j
  obtain ⟨z,eq⟩ : ∃ z : Time, z+900000000000*j.s.high = e.u :=
    ⟨e.u-settleSpan j.s,by rw [←settle_full j.s wide]; exact tsub_add_cancel_of_le (settled_first q.first)⟩
  have seen := c.seen
  have room : z+800000000000*j.s.high ≤ t := by
    have eq := congrArg NNReal.toReal eq
    rw [←NNReal.coe_lt_coe] at H
    rw [←NNReal.coe_le_coe] at seen date ⊢
    push_cast at *
    linarith
  have Xv : X ≤ e.v := c.before.le.trans (le_self_add.trans q.room.le)
  have run : j.SolidOn e.y z X := by
    refine ⟨le_self_add.trans (room.trans stop),?_,?_⟩
    · intro k on w date
      apply Fourteen.cover
      rintro r low high ⟨y,side,bad⟩
      change w < r+4*j.s.high at low
      change r ≤ w+3*j.s.high at high
      have close : |y-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ) := by
        rw [Ten.in_I] at side
        simp only [ite_true,show j.M.B=j.s.B from rfl] at side
        rw [abs_eq_max_neg]
        omega
      have back : e.u < r+attribSpan j.s := by
        refine lt_of_lt_of_le ?_ (add_le_add_right (long_history q.core.size) r)
        rw [← eq,show r+900000000004*j.s.high = (r+4*j.s.high)+900000000000*j.s.high by ring]
        exact add_lt_add_left (date.1.trans_lt low) _
      have late : r ≤ X+3*j.s.high := high.trans (add_le_add_left date.2 _)
      have seen : hitAt j.s j.L j.h e.y e.a false y r :=
        ⟨test_band on (y:=Nineteen.place j.s e.y k) (by simp) close,
          ⟨e.past f r back,late.trans ((add_le_add_left Xv _).trans e.stop)⟩,bad⟩
      exact (c.first r ⟨no_old_hit q.first q.hit seen,y,seen⟩).not_ge late
    intro w hw
    rcases le_total w e.u with h|h
    · exact q.first.row w h (by
        rw [settle_full j.s wide]; exact eq.ge.trans (add_le_add_left hw.1 _))
    exact (q.solid f c (z:=w) (h.trans le_self_add) hw.2).row w ⟨le_rfl,hw.2⟩
  exact run.reset_whole on room stop
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.settled_first
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.tidy
