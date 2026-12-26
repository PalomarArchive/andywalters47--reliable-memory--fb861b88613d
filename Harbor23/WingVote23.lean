module

public import Harbor23.Take
public import Harbor23.Clock
public import Gacs.Paper.Frontier.WorkBandDirection

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Wings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.SingleFlag Stage.Pending
open Gacs.Paper.Uniform Live Live.Parity Live.Access Template
open WorkBand WorkBand.Cycle
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {c D T t : Time} {bit : Bool}

theorem nearEnd (b : Stretch j o (seedAt j.s c) D (j.s.Q/2))
    (late : seedAt j.s c+10*j.s.high ≤ D) (past : t ≤ D)
    (step : D ≤ t+2*j.s.high) (here : belonging j.A o x t) :
    seedAt j.s c ≤ t ∧ j.s.U ≤ (j.data x t).core.val.age.val + 2*j.s.Q := by
  have since : seedAt j.s c ≤ t := le_of_add_le_add_right
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans (late.trans step))
  refine ⟨since,?_⟩
  obtain ⟨i,on,rfl⟩ := Doom.aligned (j:=j) here
  have run := (Ballot.column b.strip on b.time).during since past le_rfl
  have cost := j.body_drift (n:=2) run (by simpa only [Nat.cast_ofNat] using step)
    (fun v h => Ballot.notCut b.strip on b.time v ⟨since.trans h.1,h.2⟩)
  have q := (stages j.s).1
  have dist := pitch_distance (s:=j.s) (n:=j.s.Q/2)
    (b.strip.rows D ⟨le_self_add.trans b.time,le_rfl⟩).2.1
    on (j.s.Q/2) (by omega) (by omega) (by omega)
  have high : j.s.U ≤ (stateRow j.r j.h o D (j.s.Q/2)).age.val+j.s.Q := le_of_not_gt b.late
  change (stateRow j.r j.h o D i).age.val ≤ (stateRow j.r j.h o t i).age.val + 2*2+2 at cost
  change j.s.U ≤ (stateRow j.r j.h o t i).age.val + 2*j.s.Q
  omega

/-- A sender's post-Process permission, including after a turnover or
a grant, was already present on that side in the same decision strip. -/
theorem actualVote (stamp : captures j.r j.h o c) (cost : 3*j.s.high ≤ c)
    (dry : j.clearBand o (leadIn j.s c) (c+j.s.next.high))
    (since : c ≤ T) (next : T ≤ c+j.s.next.high) (here : belonging j.A o x T)
    (late : j.s.process < (j.data x T).core.val.age.val)
    (permit : (j.data x T).core.val.growing bit = true) :
    ∃ D, seedAt j.s c+10*j.s.high ≤ D ∧ c+j.s.next.low ≤ D ∧ D < c+j.s.next.high ∧
      Stretch j o (seedAt j.s c) D (j.s.Q/2) ∧
      let arg := atMachine (Ribbon.receiver305 g) j o (seedAt j.s c) D
      arg.center.2.1.kind ≠ .vac ∧ (j.U.Tr arg).1.kind ≠ .vac ∧
        (j.U.Tr arg).1.approval bit = true := by
  let a := Ribbon.receiver305 g
  have room := Assembly.receiver.room g
  obtain ⟨D,pay,fee,stop,b⟩ := j.datedWing room cost stamp dry
  have bud := Residual.budget j.s next fee
  let arg := atMachine a j o (seedAt j.s c) D
  have good := machineClean a j (o:=o) (lo:=seedAt j.s c) (hi:=D)
  have data := actualFeeds a j b
  have signal : ∃ t x, t ∈ Set.Icc (seedAt j.s c) D ∧ belonging j.A o x t ∧
      j.s.process < (j.data x t).core.val.age.val ∧ (j.data x t).core.val.growing bit = true := by
    rcases le_total T D with l|l
    · exact ⟨T,x,⟨le_self_add.trans ((seed_date cost).le.trans since),l⟩,here,late,permit⟩
    by_contra! absent
    have darken (t : Time) (y : ℤ) (step : D ≤ t+2*j.s.high)
        (past : t ≤ D) (h : belonging j.A o y t) : dark bit (j.data y t) (2*j.s.Q) := by
      obtain ⟨left,high⟩ := nearEnd (g:=g) (j:=j) b pay past step h
      have after : j.s.process < (j.data y t).core.val.age.val := by omega
      exact ⟨.inr high,Bool.eq_false_iff.mpr (absent t y ⟨left,past⟩ h after)⟩
    have start : leadIn j.s c+10*j.s.high ≤ D :=
      (add_le_add_left (show leadIn j.s c ≤ seedAt j.s c from le_self_add) _).trans pay
    have quiet := episode (g:=g) (j:=j) (bit:=bit) dry start bud.2.1 bud.2.2 darken
      _ le_rfl T x next (l.trans le_self_add) bud.1 here
    exact Bool.noConfusion (quiet.2.symm.trans permit)
  obtain ⟨u,y,int,own,high,on⟩ := signal
  obtain ⟨i,pitch,rfl⟩ := Doom.aligned (j:=j) own
  have made := Decision.afterProcess a j b data good int i pitch high
  have call : (!( !Control.retainVote (j.U.Tr arg).1) && (j.U.Tr arg).1.approval bit) = true :=
    (congrFun made.2.1 bit).symm.trans on
  have code := vote_issued a j arg
  rw [Finish.issuedExact a j good] at code
  have valid : (!Control.retainVote (j.U.Tr arg).1) = false ∧ (j.U.Tr arg).1.approval bit = true :=
    by simpa only [Bool.and_eq_true,Bool.not_eq_true'] using call
  have off : decide (arg.center.2.1.kind = .vac ∨ (j.U.Tr arg).1.kind = .vac) = false :=
    code.symm.trans valid.1
  have both := not_or.mp (of_decide_eq_false off)
  exact ⟨D,pay,fee,stop,b,both.1,both.2,valid.2⟩
end
end Gacs.Paper.Frontier.Cradle.Glass.Wings
