module

public import Break22.Hold
public import Break22.Capture

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Break
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}

variable {d w : Time}

theorem pitch_guard (dry : j.clearBand o d t) (warm : d+10*j.s.high ≤ a)
    (stop : r ≤ t) : j.pitchGuard o a r := by
  intro i on u date
  have late : d+7*j.s.high < u :=
    (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num : (7:Time) < 10)
      (Damage.positive j.s)) d).trans_le (warm.trans date.1)
  exact (Damage.side_test dry on (x:=pitch j o i) (y:=pitch j o i) (by simp)
    (by simp) late (date.2.trans stop)).2

/-- The widened eight-dwell damage margin at the last strict stamp
is covered by the actual clear interval, even at its first pitch. -/
theorem strict (dry : j.clearBand e.x d e.v) (warm : d+10*j.s.high ≤ a)
    (recent : e.v ≤ a+2*j.s.next.high) (stop : r ≤ e.v)
    (date : r+2*BreakCost j.s = a+j.s.next.high)
    (held : ∀ z ∈ Set.Icc a r, Nineteen.cohort j.r j.h e.x z) : DryVacant j e := by
  have clean : j.clearBand e.x a r := by
    intro y reach z old late
    exact dry y reach z ((le_self_add.trans warm).trans_lt old)
      (late.trans (add_le_add_left stop _))
  obtain ⟨p,early,late,stamp⟩ := j.break_capture (Ribbon.receiver305 g).margins.smallGap
    (Sprout.funds j) clean date held
  obtain ⟨c,pc,ct,seen,last⟩ := j.latest_before stamp (late.trans_le stop)
  have ac : a ≤ c := le_self_add.trans (early.le.trans pc)
  refine ⟨c,⟨⟨seen,ct,recent.trans (add_le_add_left ac _)⟩,last⟩,?_⟩
  rintro X h ⟨site,soon,done,hit⟩
  have pos := Damage.positive j.s
  refine dry X site h ?_ done hit
  rify at warm ac soon pos ⊢
  linarith only [warm,ac,soon,pos]

theorem reserve (j : MachineStage g) : 3014000000000*j.s.high ≤ BreakCost j.s := by
  have width := stockWidth j
  have cap : 3014000000000 ≤ bridgeLimit j.s := by unfold bridgeLimit; omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap) zero_le

theorem band (_init : j.startBirth) (dry : j.clearBand e.x d e.v)
    (warm : d+10*j.s.high ≤ w) (endAt : w+j.s.next.high ≤ e.v+BreakCost j.s)
    (spent : Spent (g:=g) j e.x w e.v) (none : ¬ExitIn j e.x w) :
    Spine.Passage.Chain.PaidBand (g:=g) j e.x w e.v := by
  have current := e.cap
  have row := (current.2.1 e.v le_rfl le_self_add).1.cohort
  have floor : 4*j.s.high ≤ w :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 10) zero_le).trans (le_add_self.trans warm)
  have price := Stage.break_four j.s (Ribbon.receiver305 g).margins.smallGap
  have size := reserve j
  have pos := Damage.positive j.s
  have room : w+3014000000000*j.s.high ≤ e.v := by
    rify at price size endAt pos ⊢
    linarith only [price,size,endAt,pos]
  exact ⟨(Damage.checked_from dry).later warm,row,floor,spent,room,
    fun _ date _ here => paid_if_no_exit none date here⟩

theorem necessary (init : j.startBirth) (noVac : ¬DryVacant j e) : Break j e := by
  intro d w dry warm recent endAt spent
  by_cases hit : ExitIn j e.x w
  · exact .inl hit
  obtain ⟨a,lo,hi,first⟩ := (band init dry warm endAt spent hit).cohort
  have wa : w ≤ a := le_self_add.trans lo
  have upper : a ≤ w+3000000000000*j.s.high := le_self_add.trans hi
  have price := Stage.break_four j.s (Ribbon.receiver305 g).margins.smallGap
  have size := reserve j
  have pos := Damage.positive j.s
  have fit : 2*BreakCost j.s ≤ a+j.s.next.high := by
    apply le_trans _ le_add_self
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans price
  obtain ⟨r,date⟩ := exists_add_of_le fit
  rw [add_comm (2*BreakCost j.s)] at date
  have stop : r ≤ e.v := by
    rify at date size endAt pos upper ⊢
    linarith only [date,size,endAt,pos,upper]
  refine .inr ⟨a,r,lo,upper,date.symm,stop,?_⟩
  by_contra lost
  have held := Phase.HoldTest.hold (pitch_guard dry (warm.trans wa) stop) first lost
  exact noVac (strict dry (warm.trans wa) (recent.trans (add_le_add_left wa _)) stop date.symm held)

end
end Gacs.Paper.Frontier.Cradle.Glass.Break
