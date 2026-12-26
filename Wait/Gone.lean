module

public import Wait.Rest

/-! CLAUDE_1, 22 December 2026. §17.5. A row caught in the middle of its turnover left an anchored
candidate, and a hot row after the strike turns that into a capture. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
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
open Cradle.Glass.Onset (fullHeat bulk grid heated)
open Cradle.Glass.Onset (bulk)
variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b c t u v w d l s z E T A o' p q r : Time}
    {i k n m N M K : ℕ}

theorem reserve_dry (dry : j.clearBand o d b) (warm : d+10*j.s.high ≤ w)
    (early : w+20000000000*j.s.high ≤ s) (done : s ≤ b) :
    Nineteen.reserve j.s j.L j.h o s := by
  rintro y lo hi ⟨u,near,bad⟩
  have pos := Damage.positive j.s
  have margin : d+56000001*j.s.high ≤ s := by
    rify at pos warm early ⊢
    linarith only [pos,warm,early]
  have bound := lt_of_add_lt_add_right (margin.trans_lt lo)
  refine dry u ?_ y (bound.trans_le le_self_add) (hi.trans (add_le_add_left done _)) bad
  rw [Ten.in_I] at near
  simp only [Bool.false_eq_true,ite_false] at near
  unfold Stage.reach
  omega

/-- The first site at the end of its period: an anchored candidate, seen cold. No later full
row is needed. -/
theorem terminal_anchor (dry : j.clearBand o d b) (warm : d+10*j.s.high ≤ w)
    (aw : w+20000000000*j.s.high ≤ a) (heat : hot j o a) (ar : a ≤ r) (rb : r ≤ b)
    (held : ∀ q ∈ Set.Icc a r, cohort j.r j.h o q)
    (on : i < j.s.Q) (top : (stateRow j.r j.h o r i).age.val = j.s.U-1) :
    ∃ p : ℕ, a < p ∧ (p:Time) ≤ r ∧ candidate j.r j.h o p ∧ Nineteen.anchor j.r j.h o p ∧
      ¬fullHeat j o p ∧ ∃ k < j.s.Q, (stateRow j.r j.h o p k).age.val = j.s.U-1 := by
  obtain ⟨p,ap,pr,before,k,site,sw,age⟩ := first_terminal ar heat on top
  obtain ⟨n,rfl⟩ := switches_integer j.gridline sw
  have pb := pr.trans rb
  have wa : w ≤ a := le_self_add.trans aw
  have da : d+10*j.s.high ≤ a := warm.trans wa
  have strip : j.Intact o a n := by
    refine ⟨fun z inside r lo hi => dry z inside r ((le_self_add.trans da).trans_lt lo)
      (hi.trans (add_le_add_left pb _)),Break.pitch_guard dry da pb,
      fun _ date => held _ ⟨date.1,date.2.trans pr⟩⟩
  have full := Crown.crown strip ap.le (fun i good =>
    lt_of_lt_of_le (by have := stockWidth j; omega : 20000000002 < 10000000000*j.s.Q)
      (heat i good)) before
  obtain ⟨high,cold⟩ := anchor_cold full site age
  have clear := (reserve_dry dry warm (aw.trans ap.le) pb).unhurt_before
    (lt_add_of_pos_right _ (Damage.positive j.s)) le_rfl
  exact ⟨n,ap,pr,⟨⟨k,site,sw⟩,clear,strip.held _ ⟨ap.le,le_rfl⟩⟩,.inr ⟨full,high⟩,cold,k,site,age⟩

/-- An old member that has not reached its cut is still old a little later. -/
theorem keep_top (run : MemberRun j.A (pitch j o i) b T) (span : T ≤ b+30000000000*j.s.high)
    (top : 100000000000 ≤ posAge j (pitch j o i) b)
    (calm : ∀ z ∈ Set.Icc b T, posAge j (pitch j o i) z < j.s.U-1) :
    posAge j (pitch j o i) b ≤ posAge j (pitch j o i) T+60000000002 := by
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite (pitch j o i) (pitch j o i) run.first
  have cap := j.grid_span run grid (n:=30000000000) (by simpa using span)
  let p (i' : ℕ) := (j.A.F (j.h (pitch j o i) (grid.date i'))).age
  have top' : 100000000000 ≤ (p 0).val := by
    simp only [p,grid.first]; exact top
  have low (n : ℕ) (l : n ≤ grid.n) : (p n).val < j.s.U-1 := calm _ ⟨(grid.point l).1,(grid.point l).2.1⟩
  have back (n : ℕ) (l : n ≤ grid.n) : (p 0).val ≤ (p n).val+n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have now := low n (Nat.le_of_succ_le l)
      have step := j.pin_step run grid l
      obtain ⟨_,next⟩ := age_step (m:=p n) (n:=p (n+1)) step
      rcases next with h|h|h
      · omega
      · omega
      exfalso
      have one := Phase.backwards step
      change min (p n).val (j.s.U-(p n).val) ≤ min (p (n+1)).val (j.s.U-(p (n+1)).val)+1 at one
      omega
  have fin := back grid.n le_rfl
  simp only [p,grid.first,grid.last] at fin
  change (j.A.F (j.h (pitch j o i) b)).age.val ≤ (j.A.F (j.h (pitch j o i) T)).age.val+_
  omega

/-- **What a row that is turning over leaves behind, whether or not it was whole at b.** Either
some site reached the end of its period after t, or the row is whole at b and beside its cut. -/
theorem turn_anchor (dry : j.clearBand o d b) (warm : d+10*j.s.high ≤ w)
    (aw : w+20000000000*j.s.high ≤ a) (first : launchRow j o a) (heat : hot j o a)
    (room : a+2*j.s.high ≤ b)
    (open' : ∀ c, a ≤ c → c+2*j.s.high ≤ b → ¬Clear j o c b) :
    (∃ p : ℕ, a < p ∧ (p:Time) ≤ b ∧ candidate j.r j.h o p ∧ Nineteen.anchor j.r j.h o p ∧
      ¬fullHeat j o p ∧ ∃ k < j.s.Q, (stateRow j.r j.h o p k).age.val = j.s.U-1) ∨
    (members j.r j.h o b ∧ j.s.U ≤ (stateRow j.r j.h o b (j.s.Q/2)).age.val+2*j.s.Q ∧
      ∃ z, b ≤ z+3*j.s.high ∧ z ≤ b ∧ candidate j.r j.h o z ∧ Nineteen.anchor j.r j.h o z) := by
  have wide := Debit.broadWidth j
  have big := large j
  have pos := Damage.positive j.s
  have mid : j.s.Q/2 < j.s.Q := by omega
  have wa : w ≤ a := le_self_add.trans aw
  have da : d+10*j.s.high ≤ a := warm.trans wa
  have safe : j.pitchGuard o a b := Break.pitch_guard dry da le_rfl
  by_cases loss : Phase.HoldTest.departure j o a b
  · left
    obtain ⟨v,_,vb,held,i,on,r,ar,_,read,_,_,top,_⟩ := loss
    obtain ⟨p,ap,pr,rest⟩ := terminal_anchor dry warm aw heat (le_self_add.trans ar.le)
      (read.before.le.trans vb) (fun q h => held q ⟨h.1,h.2.trans_lt read.before⟩) on top.1
    exact ⟨p,ap,pr.trans (read.before.le.trans vb),rest⟩
  have held := Phase.HoldTest.hold safe first loss
  by_cases some : ∃ r ∈ Set.Icc a b, ∃ k < j.s.Q, (stateRow j.r j.h o r k).age.val = j.s.U-1
  · left
    obtain ⟨r,date,k,on,top⟩ := some
    obtain ⟨p,ap,pr,rest⟩ := terminal_anchor dry warm aw heat date.1 date.2
      (fun q h => held q ⟨h.1,h.2.trans date.2⟩) on top
    exact ⟨p,ap,pr.trans date.2,rest⟩
  right
  have calm (r : Time) (date : r ∈ Set.Icc a b) (k : ℕ) (on : k < j.s.Q) :
      (stateRow j.r j.h o r k).age.val < j.s.U-1 := by
    have cap : (stateRow j.r j.h o r k).age.val < j.s.U := Fin.isLt _
    have ne : (stateRow j.r j.h o r k).age.val ≠ j.s.U-1 := fun h => some ⟨r,date,k,on,h⟩
    omega
  have rows (r : Time) (date : r ∈ Set.Icc a b) : members j.r j.h o r := by
    refine Crown.crown ⟨fun z inside s lo hi => dry z inside s ((le_self_add.trans da).trans_lt lo)
        (hi.trans (add_le_add_left date.2 _)),Break.pitch_guard dry da date.2,
        fun q h => held q ⟨h.1,h.2.trans date.2⟩⟩ date.1 (fun i good =>
      lt_of_lt_of_le (by omega : 20000000002 < 10000000000*j.s.Q) (heat i good)) ?_
    exact fun q h k on => calm q ⟨h.1,h.2.le.trans date.2⟩ k on
  obtain ⟨c,eq⟩ := exists_add_of_le (le_add_self.trans room)
  rw [add_comm] at eq
  have ac : a ≤ c := by rw [eq] at room; exact le_of_add_le_add_right room
  have cb : c ≤ b := by rw [eq]; exact le_self_add
  have bad := open' c ac eq.ge
  unfold Clear at bad
  push Not at bad
  obtain ⟨r,date,bad⟩ := bad
  have dateR : r ∈ Set.Icc a b := ⟨ac.trans date.1,date.2⟩
  have rowR := rows r dateR
  obtain ⟨k,on,old⟩ := bad rowR
  have level := pitch_distance (n:=j.s.Q/2+1) rowR.2.1 mid _ on (by omega) (by omega)
  have high : highRow j.r j.h o r := by
    change 4*j.s.U ≤ 4*(stateRow j.r j.h o r (j.s.Q/2)).age.val+3*j.s.Q
    omega
  have near : b ≤ r+2*j.s.high := eq.le.trans (add_le_add_left date.1 _)
  refine ⟨rows b ⟨le_self_add.trans room,le_rfl⟩,?_,?_⟩
  · have run : MemberRun j.A (pitch j o (j.s.Q/2)) r b :=
      row_run (k:=j.s.Q/2) rows safe mid dateR.1 dateR.2 le_rfl
    have keep := keep_top run (near.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le))) (by
        change _ ≤ (stateRow j.r j.h o r (j.s.Q/2)).age.val
        omega) (fun z h => calm z ⟨dateR.1.trans h.1,h.2⟩ _ mid)
    change (stateRow j.r j.h o r (j.s.Q/2)).age.val ≤ (stateRow j.r j.h o b (j.s.Q/2)).age.val+_ at keep
    omega
  obtain ⟨z,zr,recent,entry,mem,same⟩ := Stage.WindowCost.LiveWindow.stamp (j:=j)
    (reserve_dry dry warm (aw.trans dateR.1) dateR.2) rowR
  refine ⟨z,?_,zr.trans date.2,entry,.inr ⟨mem,?_⟩⟩
  · rify at near recent ⊢; linarith only [near,recent]
  unfold highRow at high ⊢
  rw [same z ⟨le_rfl,zr⟩]
  exact high

/-- An anchor before the strike and a hot row after it: captured in between, once a warm row at N
that stays warm is known to have a low site. -/
theorem Strip.late_capture (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ (N:Time))
    (long : (N:Time)+100000000000000000*j.s.high ≤ A) (done : A ≤ E)
    (row : cohort j.r j.h o A) (heat : hot j o A)
    (span : A ≤ (N:Time)+(K:Time)*Pace.block j)
    (size : 3000000000000*j.s.Q+K*1000000 ≤ j.s.U)
    (zN : z ≤ (N:Time)) (entry : candidate j.r j.h o z) (anchor : Nineteen.anchor j.r j.h o z)
    (near : A ≤ z+j.s.next.high)
    (low : fullHeat j o N → (∀ t ∈ Set.Icc (N:Time) A, fullHeat j o t) →
      ∃ i, Dusk.Bulk j.s i ∧ 7*posAge j (pitch j o i) N ≤ j.s.Q) :
    ∃ c, z ≤ c ∧ c ≤ A ∧ captures j.r j.h o c := by
  have wide := Debit.broadWidth j
  have NA : (N:Time) ≤ A := le_self_add.trans long
  have warm : fullHeat j o A := fun k ink =>
    ⟨Sprout.stamped row (bulk ink).site,by have := heat k (bulk ink).site; omega⟩
  obtain ⟨i,inside,small⟩ := f.low_end (X:=j.s.Q+8000000) early NA done warm span le_rfl
    (fun h all => by
      obtain ⟨i,ink,le⟩ := low h all
      exact ⟨i,ink,by omega⟩)
  have good := far_low row heat inside (by omega)
  by_cases all : ∀ t ∈ Set.Icc (N:Time) A, fullHeat j o t
  · obtain ⟨i,ink,le⟩ := low (all N ⟨le_rfl,NA⟩) all
    obtain ⟨v,Nv,vA,cand,full⟩ := f.settle_low early long done good ink (fun _ =>
      (Nat.mul_le_mul_left _ (min_le_left _ _)).trans le)
    obtain ⟨c,zc,cv,stamp,_⟩ := Nineteen.first_packet j.gridline entry anchor
      (zN.trans Nv) (vA.trans near) cand full
    exact ⟨c,zc,cv.trans vA,stamp⟩
  obtain ⟨m,Nm,mA,cold⟩ := first_cold warm all
  have Nm' : (N:Time) ≤ m := Nat.cast_le.mpr Nm
  exact f.between (early.trans Nm') (by rwa [Nat.ceil_natCast]) mA done good.peak
    (zN.trans Nm') anchor entry near

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.turn_anchor
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Strip.late_capture
