module

public import Ports.Hole
public import Wait.Across
public import Blackout22.Price

/-! CLAUDE_1, 24 December 2026. §§17.5, 19.5. A row born, or refilled, within ninety trillion dwells of a strike settles
again before the sample date. What remains is a row that was older than that at the strike. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Stage.RecoveryWindow Stage.Doom Spread Impact

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b c d h p q r s t u v w E T : Time} {y z : ℤ} {i k n : ℕ}


open Thrust in
/-- A hole near the pitch n at u: the row is settled again before T. -/
theorem hole_settles (init : j.startBirth) (off : ∀ y t, j.strike o a T y t → |y-z| ≤ 15*(j.s.B:ℤ))
    (post : j.clearBand o d T) (warm : d+10*j.s.high ≤ w) (spent : Spent (g:=g) j o w T) (row : cohort j.r j.h o T)
    (far : Far j o T) (on : n < j.s.Q) (start : a+2*j.s.high ≤ u)
    (none : ∀ y, |y-pitch j o n| ≤ 4000000*(j.s.B:ℤ) → ∀ t ∈ Set.Icc u (u+4*j.s.high), ¬belonging j.A o y t)
    (wh : w+20000000000*j.s.high ≤ h) (uh : u ≤ h) (cap : h+1 ≤ u+100000000000000*j.s.high)
    (late : h+1+100000000000000000*j.s.high ≤ T) :
    ∃ v, h ≤ v ∧ v ≤ T ∧ candidate j.r j.h o v ∧ patient j.r j.h o v := by
  have wide := Debit.broadWidth j
  obtain ⟨i,ink,near,away⟩ := pick_site j o z on
  have f : Strip j o d w T := ⟨init,post,warm,spent,row⟩
  have lo : h ≤ (⌈h⌉₊:Time) := Nat.le_ceil h
  have hi : (⌈h⌉₊:Time) ≤ h+1 := (Nat.ceil_lt_add_one zero_le).le
  obtain ⟨v,hv,vT,rest⟩ := f.settle_low (N:=⌈h⌉₊) (A:=T) (i:=i) (wh.trans lo) ((add_le_add_left hi _).trans late) le_rfl far ink
    (fun hot => by
      have small := low_after init off (Onset.bulk ink).site away start (uh.trans lo)
        (hi.trans (le_self_add.trans late)) (hi.trans cap) (fun y close t date => by
          refine none y ?_ t date
          have := abs_sub_le y (pitch j o i) (pitch j o n)
          have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
          omega) hot.1
      omega)
  exact ⟨v,lo.trans hv,vT,rest⟩

/-- Nobody lives in the colony during the ten dwells before a birth. -/
theorem birth_none (birth : AfterGap (g:=g) j o x b) (eq : u+10*j.s.high = b) (when : t ∈ Set.Icc u (u+4*j.s.high)) (y : ℤ) :
    ¬belonging j.A o y t := by
  have pos := Damage.positive j.s
  have wide := Debit.broadWidth j
  have big : 100*j.s.high ≤ 600*(j.s.Q:Time)*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 100 ≤ 600*j.s.Q by omega)) zero_le
  refine birth.2 y t ?_ ?_
  · have := when.2; rify at this eq pos ⊢; linarith only [this,eq,pos]
  have := when.1
  rify at this eq pos big ⊢; linarith only [this,eq,pos,big]

open Thrust in
/-- A strike in [p,d]. Either the row settles between its birth b and T, or the row is much older than the strike and
has no leftover stock either for ninety trillion dwells before it. -/
theorem settled_or_old (init : j.startBirth) (off : ∀ y t, j.strike o a T y t → |y-z| ≤ 15*(j.s.B:ℤ))
    (before : j.clearBand o a p) (post : j.clearBand o d T) (pd : p ≤ d) (dp : d ≤ p+36*j.s.high)
    (room : a+100000000000000*j.s.high ≤ p) (owner : LastOwner (g:=g) j o x b T)
    (row : cohort j.r j.h o T) (far : Far j o T)
    (ripe : b+12000000000*halfRead j.s ≤ T) (long : d+12000000000*halfRead j.s ≤ T) :
    (∃ v, b ≤ v ∧ v ≤ T ∧ candidate j.r j.h o v ∧ patient j.r j.h o v) ∨
    ∃ m, m+90000000000000*j.s.high = p ∧ b ≤ m ∧ Spent (g:=g) j o (m+1) p ∧
      Spent (g:=g) j o (d+3100000000*j.s.high+1) T := by
  have pos := Damage.positive j.s
  have wide := Debit.broadWidth j
  have one : (1:Time) ≤ j.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from (scales_pos j.s.plan.large j.s.n).2.2)
  have size : 1000000000000000000000000000000*j.s.high ≤ halfRead j.s := by
    unfold halfRead
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1000000000000000000000000000000 ≤ j.s.Q)) zero_le
  let S := d+3100000000*j.s.high
  -- a birth or a stock at the date e, with w at most a little later
  have born (w : Time) (dw : S ≤ w) (lim : w+90000000000000*j.s.high ≤ T) (spent : Spent (g:=g) j o w T)
      (be : w ≤ b+91000000000000*j.s.high) : ∃ v, b ≤ v ∧ v ≤ T ∧ candidate j.r j.h o v ∧ patient j.r j.h o v := by
    obtain ⟨u,eq⟩ := exists_add_of_le (show 10*j.s.high ≤ b by
      unfold S at dw
      rify at room pd dw be pos ⊢; linarith only [room,pd,dw,be,pos,NNReal.coe_nonneg a])
    rw [add_comm] at eq
    let h := max w b+20000000000*j.s.high
    have wb : w ≤ max w b := le_max_left _ _
    have bb : b ≤ max w b := le_max_right _ _
    have top : max w b ≤ b+91000000000000*j.s.high := max_le be le_self_add
    have late : h+1+100000000000000000*j.s.high ≤ T := by
      rcases le_total w b with c|c
      · have e : max w b = b := max_eq_right c
        unfold h; rw [e]
        rify at ripe size one pos ⊢; linarith only [ripe,size,one,pos]
      have e : max w b = w := max_eq_left c
      unfold h
      rify at ripe size one pos top ⊢; linarith only [ripe,size,one,pos,top]
    obtain ⟨v,hv,rest⟩ := hole_settles (n:=0) (h:=h) (u:=u) (w:=w) init off post
      (by unfold S at dw; rify at dw pos ⊢; linarith only [dw,pos]) spent row far (by omega)
      (by unfold S at dw; rify at room pd dw be pos eq ⊢; linarith only [room,pd,dw,be,pos,eq])
      (fun y _ t date => birth_none owner.1 eq.symm date y) (add_le_add_left wb _)
      (by unfold h; rify at eq bb pos ⊢; linarith only [eq,bb,pos])
      (by unfold h; rify at eq top one pos ⊢; linarith only [eq,top,one,pos]) late
    exact ⟨v,(bb.trans le_self_add).trans hv,rest⟩
  rcases last_stock (g:=g) (j:=j) (s:=S) (E:=T) o with quiet|⟨q,n,on,Sq,qT,base,old,quiet⟩
  · by_cases young : p ≤ b+90000000000000*j.s.high
    · left
      refine born (S+1) le_self_add ?_ quiet ?_
      · unfold S; rify at long size one pos ⊢; linarith only [long,size,one,pos]
      unfold S; rify at young dp one pos ⊢; linarith only [young,dp,one,pos]
    push Not at young
    obtain ⟨m,eq⟩ := exists_add_of_le (show 90000000000000*j.s.high ≤ p by
      rify at room pos ⊢; linarith only [room,pos,NNReal.coe_nonneg a])
    rw [add_comm] at eq
    rcases last_stock (g:=g) (j:=j) (s:=m) (E:=p) o with quiet'|⟨q,n,on,mq,qp,base,old,_⟩
    · exact .inr ⟨m,eq.symm,by rify at young eq ⊢; linarith only [young,eq],quiet',quiet⟩
    left
    obtain ⟨u,date⟩ := exists_add_of_le (show 3000000000*j.s.high ≤ q by
      rify at mq eq room pos ⊢; linarith only [mq,eq,room,pos,NNReal.coe_nonneg a])
    rw [add_comm] at date
    have ua : a+20*j.s.high ≤ u := by rify at mq eq room pos date ⊢; linarith only [mq,eq,room,pos,date]
    obtain ⟨v,hv,rest⟩ := hole_settles (n:=n) (h:=S+1+20000000000*j.s.high) (u:=u) (w:=S+1) init off post
      (by unfold S; rify at pos ⊢; linarith only [pos]) quiet row far on
      (by rify at ua pos ⊢; linarith only [ua,pos])
      (fun y near t when => empty_before before qp ua date.symm base old near when) le_rfl
      (by unfold S; rify at date qp pd pos ⊢; linarith only [date,qp,pd,pos])
      (by unfold S; rify at date mq eq dp one pos ⊢; linarith only [date,mq,eq,dp,one,pos])
      (by unfold S; rify at long size one pos ⊢; linarith only [long,size,one,pos])
    refine ⟨v,le_trans ?_ hv,rest⟩
    unfold S; rify at young eq pd pos ⊢; linarith only [young,eq,pd,pos]
  left
  have cap : q ≤ max b (d+10*j.s.high)+1202*halfRead j.s := by
    by_contra! over
    have b1 := (add_le_add_left (le_max_left b (d+10*j.s.high)) (1202*halfRead j.s)).trans over.le
    have d1 := (add_le_add_left (le_max_right b (d+10*j.s.high)) (1202*halfRead j.s)).trans over.le
    exact Blackout.noLate row owner post (by omega) b1 d1 qT qT base old
  have capT : q+1000000000*halfRead j.s ≤ T := by
    rcases le_total b (d+10*j.s.high) with c|c
    · rw [max_eq_right c] at cap
      rify at cap long size pos ⊢; linarith only [cap,long,size,pos]
    rw [max_eq_left c] at cap
    rify at cap ripe size pos ⊢; linarith only [cap,ripe,size,pos]
  by_cases order : q ≤ b
  · refine born (q+1) (Sq.trans le_self_add) ?_ quiet ?_
    · rify at capT size one pos ⊢; linarith only [capT,size,one,pos]
    rify at order one pos ⊢; linarith only [order,one,pos]
  push Not at order
  obtain ⟨u,date⟩ := exists_add_of_le (show 3000000000*j.s.high ≤ q by
    unfold S at Sq; rify at Sq pos ⊢; linarith only [Sq,pos,NNReal.coe_nonneg d])
  rw [add_comm] at date
  have ud : d+20*j.s.high ≤ u := by unfold S at Sq; rify at Sq date pos ⊢; linarith only [Sq,date,pos]
  obtain ⟨v,hv,rest⟩ := hole_settles (n:=n) (h:=q+1+20000000000*j.s.high) (u:=u) (w:=q+1) init off post
    (by unfold S at Sq; rify at Sq pos ⊢; linarith only [Sq,pos]) quiet row far on
    (by rify at ud pd room pos ⊢; linarith only [ud,pd,room,pos])
    (fun y near t when => empty_before post qT ud date.symm base old near when) le_rfl
    (by rify at date pos ⊢; linarith only [date,pos])
    (by rify at date one pos ⊢; linarith only [date,one,pos])
    (by rify at capT size one pos ⊢; linarith only [capT,size,one,pos])
  exact ⟨v,(order.le.trans (le_self_add.trans le_self_add)).trans hv,rest⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
#print axioms Gacs.Paper.Frontier.Cradle.Glass.settled_or_old
