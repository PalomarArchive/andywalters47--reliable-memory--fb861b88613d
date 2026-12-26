module

public import Gacs.Paper.Frontier.ChargeClosing

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks.Patch
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 1350000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi t v q : Time}
    {i k pivot α β : ℕ} {r : Fin 3}
open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable {d e n z l : ℕ} {u w : Time}
open Parity.Height Cycle.Deposit

open Live.Protection
variable {s : Level} {x y : Memory} {bit : Bool}
variable (move : Update s i d x y)
include move

theorem Update.during (day : opened s ≤ d) (last : d ≤ Crossing.tallyAt s) :
    ∃ z : Ten.Input View, z.center.old = x ∧
      ∀ k, own k → (Banks.branch s i d).put = none →
        (Banks.branch s i d).move k = none →
        y.narrow k = actBit (operand z) (x.narrow k) ((Banks.branch s i d).action k) := by
  obtain ⟨z,advance,m,_,addr,age,old,rows⟩ := move.rows
  refine ⟨z,old,?_⟩
  intro k ok put mv
  have f := TailRails.protectedRow (cfg:=cfg s) (s:=s) m
    (by rw [age];exact day) (by rw [age];exact last.trans_lt (sequence s 0).full) advance
  rw [addr,age] at f
  refine ((rows k (count ok)).trans (congrFun f k)).trans ?_
  refine (action z _ ok put mv).trans ?_
  rw [old]

theorem Update.untouchedAt (key : guardedPin k) (day : opened s ≤ d)
    (last : d ≤ Crossing.tallyAt s) (quiet : clearAt (Banks.branch s i d) k) :
    y.narrow k = x.narrow k := by
  obtain ⟨z,_,row⟩ := move.during day last
  rw [row k (freeKey key) quiet.1 quiet.2.1,quiet.2.2];rfl

theorem Update.quiet (on : i < s.Q) (scale : Scale s.plan n)
    (key : guardedPin k) (day : opened s ≤ d) (last : d ≤ Crossing.tallyAt s)
    (skip : ∀ r : Fin 3, d < leave s r →
      (external k ∨ duplex s r ≤ d) ∧ Warp.away k (Slot.vote r.val)) :
    y.narrow k = x.narrow k := by
  apply move.untouchedAt key day last
  rcases lt_or_ge d (Crossing.first s) with early|done
  · obtain ⟨r,u,w⟩ := Banks.available _ day early
    rw [running u w,dispatch u]
    exact onceQuiet scale on key (skip r w).1 (skip r w).2
  exact lateQuiet _ _ done last key

theorem Update.preserved (on : i < s.Q) (scale : Scale s.plan n)
    (live : Crossing.tag false x.votes.order) (fee : Crossing.doneAt s < s.growing)
    (early : initial k) (day : s.process ≤ d) (last : d ≤ Crossing.tallyAt s) :
    y.narrow k = x.narrow k := by
  rcases lt_or_ge d (opened s) with old|now
  · exact move.refresh live fee early day old
  have h : external k ∧ guardedPin k ∧ (k < 10 ∨ 16 ≤ k) := by
    obtain ⟨bit,g|g⟩ := early <;> subst k <;> cases bit <;> unfold external guardedPin <;> decide
  exact move.quiet on scale h.2.1 now last (fun r _ => ⟨.inl h.1,skipOther k h.2.2 h.2.1 r⟩)

theorem Update.pasted (bit useDraw : Bool) (low : enter s r + (visit s 0).gap ≤ d)
    (high : d < duplex s r) :
    y.narrow (Slot.box (localTo useDraw) bit) = x.narrow (Slot.box (origin useDraw) bit) := by
  have l := (sequence s r).inTime.trans ((Nat.le_add_right _ _).trans low)
  have h := high.trans_le ((distance s r).2.2.trans ((sequence s r).endTime.trans (sequence s r).combine))
  obtain ⟨z,old,row⟩ := move.during l h.le
  rw [running ((Nat.le_add_right _ _).trans low) (high.trans_le (distance s r).2.2),
    opening low high] at row
  have key : own (Slot.box (localTo useDraw) bit) :=
    by unfold own localTo; cases useDraw <;> cases bit <;> decide
  have inc : initial (Slot.box (origin useDraw) bit) :=
    ⟨bit,by cases useDraw; exact Or.inl rfl;exact Or.inr rfl⟩
  rw [row _ key rfl rfl,(copyBits useDraw bit).2]
  change operand _ (none,_) = _
  rw [ground _ (original _ inc) rfl,old]

theorem Update.afterPaste (bit useDraw : Bool) (on : i < s.Q) (scale : Scale s.plan n)
    (low : duplex s r ≤ d) (high : d ≤ Crossing.tallyAt s)
    (last : useDraw = false → r = 2) (reader : useDraw = true → d < leave s r) :
    y.narrow (Slot.box (localTo useDraw) bit) = x.narrow (Slot.box (localTo useDraw) bit) := by
  let k := Slot.box (localTo useDraw) bit
  have key : guardedPin k ∧ 16 ≤ k := by
    unfold guardedPin k localTo;cases useDraw <;> cases bit <;> decide
  have p := distance s r
  apply move.untouchedAt key.1 (p.2.1.le.trans low) high
  rcases lt_or_ge d (leave s r) with inPass|after
  · have start : enter s r ≤ d := (Nat.le_add_right _ _).trans low
    rw [running start inPass,dispatch start]
    exact onceQuiet scale on key.1 (.inr low) (skipOther _ (.inr key.2) key.1 r)
  have f : r = 2 := last (by cases useDraw; rfl; exact (after.not_gt (reader rfl)).elim)
  rw [f,(cutTwo _ r).1] at after
  exact lateQuiet _ _ after high key.1

theorem Update.afterPulse (bit : Bool) (on : i < s.Q) (scale : Scale s.plan n)
    (low : leave s r ≤ d) (high : d ≤ Crossing.tallyAt s) :
    y.narrow (Slot.box (Slot.vote r.val) bit) = x.narrow (Slot.box (Slot.vote r.val) bit) := by
  have key : external (Slot.box (Slot.vote r.val) bit) ∧
      guardedPin (Slot.box (Slot.vote r.val) bit) := by
    unfold external guardedPin Slot.box Slot.vote
    cases bit <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  have p := distance s r
  exact move.quiet on scale key.2 (p.2.1.le.trans (p.2.2.trans low)) high
    (fun z h => ⟨.inl key.1,untouched (some r) (some z) bit (fun e => terminal low h (Option.some.inj e))⟩)

end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
