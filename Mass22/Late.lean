module

public import Mass22.Slot

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Mass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

variable {T : Time}

/-- A gap whose triggering strike is far enough back to pay for
the guard from the exact row at r through the terminal cohort. -/
structure Late (j : MachineStage g) (o : ℤ) (c r T : Time) (X : ℤ) (z : Time) : Prop where
  init : j.startBirth
  spent : SpentAfter j o T
  gap : FirstGap j o c r T
  cluster : Damage.Cluster j o c T X z
  old : 16*z+halfRead j.s < 16*r
  row : cohort j.r j.h o r
  terminal : cohort j.r j.h o T

namespace Late
variable (f : Late j o c r T X z)
include f

theorem warm : z+40*j.s.high+10*j.s.high ≤ r := by
  have pos := Damage.positive j.s
  have wide := Span.wide j
  have old := f.old
  rify at pos wide old ⊢;linarith only [pos,wide,old]

theorem dry : j.clearBand o r T :=
  fun y on p lo hi => f.cluster.dry y on p ((le_self_add.trans f.warm).trans_lt lo) hi

theorem stock : Spent (g:=g) j o (traceStart j.s r) T := by
  have floor : 4*j.s.high ≤ r :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 10) zero_le).trans
      (le_add_self.trans f.warm)
  obtain ⟨l,date⟩ := exists_add_of_le (show 2*j.s.high ≤ r from
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans floor)
  rw [add_comm] at date
  have ready : 2*j.s.high ≤ l := by
    rify at floor date ⊢;linarith only [floor,date]
  exact Damage.spent_from f.dry f.spent (f.cluster.columns date.symm f.gap.after)
    ready date.symm le_rfl le_self_add f.row

/-- Any restored cohort during this part of the gap would give
a candidate strictly in the excluded open interval. -/
theorem missing (from₀ : r+60000000*j.s.high ≤ t) (within : t ≤ r+halfRead j.s)
    (row : Nineteen.cohort j.r j.h o t) : False := by
  have endAt := Damage.half_end f.gap.toGapDates
  have ready : r+56000001*j.s.high ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans from₀
  obtain ⟨u,ut,near,stamp⟩ :=
    Nineteen.cohort.latest (M:=j.M) row j.ground.regular rfl rfl rfl j.ground.tests
      (Recall.reserve f.dry ready (within.trans endAt))
  have prior : r+j.s.high ≤ t := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 60000000)) _).trans from₀
  have strict : r+halfRead j.s < r+Nineteen.lookback j.s := by
    rw [two_halves,←add_assoc];exact lt_add_of_pos_right _ (Thrust.positive j)
  exact f.gap.gap u (lt_of_add_lt_add_right (prior.trans_lt near))
    ((ut.trans within).trans_lt strict) stamp

theorem exit (start : r+60000000*j.s.high ≤ t)
    (room : t+terminalSpan j.s ≤ r+halfRead j.s) : ExitIn j o t := by
  by_contra none
  have floor : 4*j.s.high ≤ t :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 60000000) zero_le).trans
      (le_add_self.trans start)
  have dry : r+10*j.s.high ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans start
  have ready : traceStart j.s r ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans start
  have band : PaidBand (g:=g) j o t T :=
    ⟨(Damage.checked_from f.dry).later dry,f.terminal,floor,
      fun _ date => f.stock _ ⟨ready.trans date.1,date.2⟩,
      room.trans (Damage.half_end f.gap.toGapDates),
      fun _ date _ mem => paid_if_no_exit none date mem⟩
  obtain ⟨a,first,last,row⟩ := band.cohort
  have cap : a ≤ t+terminalSpan j.s := le_self_add.trans
    (last.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
  exact f.missing (start.trans (le_self_add.trans first)) (cap.trans room) (row a ⟨le_rfl,le_self_add⟩)

end Late

end
end Gacs.Paper.Frontier.Cradle.Glass.Mass
