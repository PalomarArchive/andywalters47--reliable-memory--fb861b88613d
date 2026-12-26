module

public import Estuary23.Both
public import Survey23.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Stage.WindowCost Stage.Pending WorkBand WorkBand.Cycle
open WorkBand.Cycle.Shelter.Duet WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New} {o y : ℤ} {T c S : Time} {d : Bool}

theorem payWindow (init : j.startBirth) (clock : Twenty.Clock j.r j.h j.c j.M)
    (done : installed j init) (survey : Survey j e)
    (side : o = Ten.shift e.x (!d) j.s.next.B)
    (prior : T < e.v) (soon : e.v ≤ T+10000000000000000000000*halfRead j.s)
    (mem : belonging j.A o y T)
    (late : j.s.process+4*j.s.Q < (j.data y T).core.val.age.val)
    (flag : (j.data y T).core.val.growing d = true)
    (ink : (j.data y T).core.val.color = e.read.2.1.core.val.color)
    (ordered : e.a ≤ S) (dry : j.clearBand o S T)
    (lead : S+j.s.next.high ≤ T+10000000000000000000000*halfRead j.s)
    (pay : double j e (!d) o y T)
    (allDry : ∀ c, captures j.r j.h o c → 3*j.s.high ≤ c →
      j.clearBand o (leadIn j.s c) (max (c+j.s.next.high) e.v) →
      c ≤ T → T ≤ c+j.s.next.high →
      (∃ z, Newborn.ArmAt j e (!d,z)) ∧ standing j.r j.h o e.v) :
    (∃ z, Newborn.ArmAt j e (!d,z)) ∧ standing j.r j.h o e.v := by
  subst o
  let o := Ten.shift e.x (!d) j.s.next.B
  have fee := passage_room j.s (Assembly.receiver.room g)
  have wide := Tide.large_half j
  have pos := Tide.high_pos j
  have start : S+10*j.s.high+12000000000*halfRead j.s ≤ T := by
    rify at fee wide pos lead ⊢;linarith only [fee,wide,pos,lead]
  obtain ⟨X,b,owner⟩ := FirstInk.latest (g:=g) (j:=j) mem
  have time : 11000000000*halfRead j.s ≤ T := by
    rify at start pos wide ⊢
    linarith only [start,pos,wide,show (0:ℝ) ≤ (S:ℝ) by positivity]
  obtain ⟨E,eq⟩ := exists_add_of_le time
  rw [add_comm] at eq
  obtain ⟨c,at₀,past,next,stamp,_⟩ :=
    (survey d y X b S T prior.le mem flag dry start owner).2.2 lead E eq.symm
  have margin : c+3*j.s.high ≤ e.v := by
    rify at past eq prior wide pos ⊢
    linarith only [past,eq,prior,wide,pos]
  have ct := past.le.trans (le_self_add.trans eq.ge)
  have cost := (add_le_add_left ordered _).trans at₀
  let C := e.v+j.s.next.high-3*j.s.high
  have ec : C+3*j.s.high=e.v+j.s.next.high :=
    tsub_add_cancel_of_le ((by
      rify at fee wide pos ⊢; linarith only [fee,wide,pos] : 3*j.s.high ≤ j.s.next.high).trans le_add_self)
  by_cases good : j.clearBand o S C
  · apply allDry c stamp (le_add_self.trans cost) _ ct next
    have upper : max (c+j.s.next.high) e.v ≤ C := by
      apply max_le
      · apply le_of_add_le_add_right (a:=3*j.s.high)
        rw [ec,add_right_comm]
        exact add_le_add_left margin _
      apply le_of_add_le_add_right (a:=3*j.s.high)
      rw [ec]
      exact add_le_add_right (by rify at fee wide pos ⊢;linarith only [fee,wide,pos]) _
    intro z hz t l u
    exact good z hz t ((le_tsub_of_add_le_right at₀).trans_lt l) (u.trans (add_le_add_left upper _))
  unfold Stage.clearBand at good
  push Not at good
  obtain ⟨x,loc,z,lo,hi,fault⟩ := good
  have after : T+3*j.s.high < z := lt_of_not_ge fun h => dry x loc z lo h fault
  have before := hi.trans ec.le
  have near : |o-e.x| ≤ (j.s.next.B:ℤ) := by
    unfold o Ten.shift
    cases d <;> simp
  have right : e.v ≤ e.a+2*j.s.next.high := e.soon
  have guard : j.protectedBand o e.a e.a C := by
    apply j.flank_watch e.wideAt near
    · rify at fee wide pos ⊢; linarith only [fee,wide,pos]
    rw [ec]
    rify at right ⊢; linarith only [right]
  have strike : j.strike o e.a C x z := ⟨loc,ordered.trans_lt lo,hi,fault⟩
  have member : 10*e.x-21*(j.s.next.B:ℤ) ≤ 10*x ∧ 10*x < 10*e.x+31*(j.s.next.B:ℤ) := by
    unfold Stage.reach at loc
    rw [abs_le] at near
    omega
  have budget : e.v ≤ T+j.s.next.high/4 := by
    rify at fee wide pos soon ⊢; linarith only [fee,wide,pos,soon]
  have charge : Charge j e o T x z :=
    ⟨(guard x loc z (ordered.trans_lt lo) hi).1,member,loc,fault,init,clock,prior,budget,
      .inl (le_self_add.trans after.le),before⟩
  have whole : j.clearBand o e.a T := by
    intro i h t l r bad
    have small : j.strike o e.a C i t := ⟨h,l,r.trans (after.le.trans hi),bad⟩
    have close := (j.near_hit guard strike small).2.2
    have intime : S < t+3*j.s.high := by
      rify at start close after wide pos ⊢; linarith only [start,close,after,wide,pos]
    exact dry i h t intime r bad
  exact bothPayments charge done rfl stamp ct cost next whole mem late
    (by simpa only [Bool.not_not] using flag) ink pay
end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor

