module

public import Finish.First
public import Wait.After
public import Gacs.Paper.Time19.Wide
public import Gacs.Paper.Gap15.ClockOriginStart
public import Gacs.Paper.Frontier.WorkBandCoverage

/-! CLAUDE_1, 23 December 2026. §§19.12, 20.2. What a struck computation period gives the vote lemmas: the wide
guard, a protected band from the lead-in to the end, a start past three dwells, and, if the end has a
candidate at all, linked dates over the whole period and a first capture after the opening one. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
open Cradle.Glass.Thrust (Between)
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {w date : Time}

theorem size_ok (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) : 400000000 ≤ j.s.plan.R :=
  (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)

/-- The period is short: it ends within two upper dwells of its start. -/
theorem soon_ends (e : j.Task) : e.v ≤ e.u+2*j.s.next.high :=
  e.event.2.2.2.trans (add_le_add_left (Twenty.first j.r j.h e.event).1 _)

/-- **One island gives the wide guard, so the protected band holds up to the end.** -/
theorem wide_band (e : j.Task) (hit : e.oneIsland) :
    j.protectedBand e.x e.a (leadIn j.s e.u) e.v := by
  have wide := Time19.wideIsland j e hit
  have au := (Twenty.first j.r j.h e.event).1
  have cost : 6*j.s.high < j.s.next.high := by
    have pos : 0 < j.s.high := by
      unfold Level.high
      exact_mod_cast (scales_pos j.s.plan.large j.s.n).2.2
    exact (mul_lt_mul_of_pos_right (by norm_num : (6:Time) < 56000001) pos).trans_le
      (le_add_self.trans (anchor_room _ (size_ok g j)))
  refine j.arm_watch wide (by simp) ?_ ?_
  · have t : e.u ≤ leadIn j.s e.u+3*j.s.high := le_tsub_add
    rify at t au cost ⊢
    linarith only [t,au,cost,NNReal.coe_nonneg j.s.high,NNReal.coe_nonneg j.s.next.high]
  have last : e.v ≤ e.a+2*j.s.next.high := e.event.2.2.2
  rify at last cost ⊢
  linarith only [last,cost,NNReal.coe_nonneg j.s.high]

/-- The opening capture comes after three dwells: a fresh stamp at every address needs a strike near both
ends of the colony. -/
theorem late_start (init : j.startBirth) (e : j.Task) (hit : e.oneIsland) : 3*j.s.high ≤ e.u := by
  have paid := wide_band e hit
  have large := size_ok g j
  by_contra! early
  rw [leadIn,tsub_eq_zero_of_le early.le] at paid
  have small : e.u ≤ 300000000002*j.s.high :=
    early.le.trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have strike (i : ℕ) (on : i < j.s.Q) : ∃ x t, j.strike e.x 0 e.v x t ∧
      100*|x-Nineteen.place j.s e.x i| ≤ 9*(j.s.next.B:ℤ) := by
    by_contra fail
    apply j.early_stamp init large e.before.1.2.2 on _ small
    intro x near t time _ bad
    have loc := Ten.in_I.mp (Nineteen.test_interior on near)
    simp only [Bool.false_eq_true,ite_false] at loc
    have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    exact fail ⟨x,t,⟨by unfold Stage.reach;omega,by positivity,
      time.trans (add_le_add_left e.event.2.2.1.1.le _),bad⟩,near⟩
  have sz := patch_size (s:=j.s) large
  obtain ⟨x,t,left,l⟩ := strike 0 (by omega)
  obtain ⟨y,q,right,r⟩ := strike (j.s.Q-1) (by omega)
  have close := (j.near_hit paid left right).1
  have big : 500*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have pos : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
  unfold Nineteen.place at l r
  rw [(limits j.s).1,Nat.cast_mul,abs_eq_max_neg] at l r
  rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,sub_mul,one_mul] at r
  rw [Nat.cast_zero,zero_mul] at l
  unfold Restore.near at close
  omega

/-- The value is constant and present before the end, so candidates never lapse there; a candidate at the
end closes the link. -/
theorem linked (latest : Nineteen.last j.r j.h e.x date e.v) (ud : e.u ≤ date) :
    linkedDates j.r j.h e.x e.u e.v := by
  intro t ht
  rcases ht.2.lt_or_eq with lt|rfl
  · have same : decoded j.r j.h e.x t = decoded j.r j.h e.x e.u :=
      Fourteen.throughout (right_discrete (decoded_grid j.r j.h j.gridline)) e.event.2.2.1 ht.1 lt
    have here : j.U.L.present (decoded j.r j.h e.x t) := by erw [same]; exact e.event.2.1
    obtain ⟨z,last,_⟩ := Nineteen.actual j.r j.h j.gridline here
    rcases le_total e.u z with uz|zu
    · exact ⟨z,uz,last.1,last.2.1,last.2.2.1⟩
    exact ⟨e.u,le_rfl,ht.1,last.2.1.trans_le (add_le_add_left zu _),e.before.1⟩
  exact ⟨date,ud,latest.1,latest.2.1,latest.2.2.1⟩

/-- **The period up to its first later capture, in the form the vote lemmas ask for.** -/
theorem first_between (init : j.startBirth) (e : j.Task) (hit : e.oneIsland)
    (latest : Nineteen.last j.r j.h e.x date e.v) :
    ∃ w, e.u < w ∧ captures j.r j.h e.x w ∧ Between j e.x e.a e.v e.u w := by
  obtain ⟨w,uw,wv,cap,none⟩ := first_after init latest
  have eq := terminal_date j.gridline (reads_safe init) e.openAt e.event latest
  exact ⟨w,uw,cap,{
    band := wide_band e hit
    link := linked latest (eq ▸ e.event.2.2.1.1.le)
    none := none
    stop := wv
    last := cap.1.2.2
    cost := late_start init e hit }⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.first_between
