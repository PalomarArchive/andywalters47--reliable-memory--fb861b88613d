module

public import Gacs.Paper.Frontier.BankClock
public import Gacs.Paper.Frontier.ReceiptWalk
public import Gacs.Paper.Uniform.LiveCallerIdle
public import Gacs.Paper.Frontier.WorkBandPacked

/-! §§18.1, 19.4. One genuine pre-Compute call on the installed physical or simulated floor. Keep the actual previous observation and its operands, including any in-flight operation at the initial date. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
variable {both : Bool}
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)

def port (j : Stage D δ) (o : ℤ) (i : ℕ) (t : Time) :=
  Caller.Field.portsAt D.toTower j.n (portsAt j o i t)

def data (j : Stage D δ) (o : ℤ) (i : ℕ) (t : Time) (k : ℕ) :=
  (memory j o i t).narrow (Slot.box k false)

variable (call : Read j o lo hi i w u t)
include b on call

theorem stale : (port j o i u).center.old = memory j o i w ∧
    (port j o i u).center.head = Live.face (j.cell (j.h (point j o i) w)).2
      (memory j o i w).fresh := by
  have kept : (a.frame.cell j.n (j.h (point j o i) t)).2.kind = .member :=
    ((b.strip.rows t ⟨call.start.trans call.before.le,call.endAt⟩).2.2 i on).2
  have off : (a.frame.cell j.n (j.h (point j o i) u)).2.core.val.age.val ≠ j.s.U-1 := by
    rw [call.held]
    exact (Ballot.notCut b.strip on b.time _ ⟨call.start,call.before.le.trans call.endAt⟩).ne
  obtain ⟨_,_,⟨head,old⟩,_⟩ := fullStep (n:=j.n) a call.action.called
    (show (a.frame.cell j.n (j.h (point j o i) t)).2.kind.live by rw [kept];decide) off
  unfold memory
  rw [← call.held]
  exact ⟨old,head⟩

theorem member : (port j o i u).center.head.member = true := by
  rw [(stale a j b on call).2]
  exact decide_eq_true (((b.strip.rows w ⟨call.start,call.before.le.trans call.endAt⟩).2.2 i on).2)

theorem date : (port j o i u).center.head.age = heightAt j o i u := by
  rw [(stale a j b on call).2]
  exact congrArg (fun v => (j.A.F v).age.val) call.held.symm

/-- Only the bits the receiver does not own. -/
theorem placed (k : ℕ) (fit : k < Live.Ribbon.count) (slot : k < 4 ∨ (8 ≤ k ∧ k < 10) ∨ 19 ≤ k) :
    (memory j o i t).narrow k = Live.Caller.copyLane (port j o i u)
      (Live.Caller.route j.s (port j o i u)) k := by
  have kept : (a.frame.cell j.n (j.h (point j o i) t)).2.kind = .member :=
    ((b.strip.rows t ⟨call.start.trans call.before.le,call.endAt⟩).2.2 i on).2
  have off : (a.frame.cell j.n (j.h (point j o i) u)).2.core.val.age.val ≠ j.s.U-1 := by
    rw [call.held]
    exact (Ballot.notCut b.strip on b.time _ ⟨call.start,call.before.le.trans call.endAt⟩).ne
  obtain ⟨aux,adv,_,bits⟩ := fullStep (n:=j.n) a call.action.called
    (show (a.frame.cell j.n (j.h (point j o i) t)).2.kind.live by rw [kept];decide) off
  have idle : Rest.idleAge j.s (port j o i u).center.head.age := by
    rw [date a j b on call]
    exact .inl call.early
  have reply := Live.Caller.idle ⟨.guarded,305,aux⟩ rfl (member a j b on call) idle
    (le_trans (show Live.calendarFee 305 ≤ 400000000 by decide) b.room) Live.Recover.Receiver.program false adv (same:=false) k slot
  exact (bits k fit).trans reply

theorem center (h : Bool) :
    (memory j o i t).narrow (Slot.box Slot.util h) =
      (memory j o i w).narrow (Slot.box Slot.util h) := by
  rw [placed a j b on call _ (by cases h <;> decide) (by cases h <;> decide)]
  rw [Live.Caller.keep _ _ _ (by cases h <;> decide) (Live.Caller.cleanUtil _ _ h)]
  rw [(stale a j b on call).1]

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

