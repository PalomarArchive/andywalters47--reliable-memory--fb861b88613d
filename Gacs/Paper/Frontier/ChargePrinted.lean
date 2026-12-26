module

public import Gacs.Paper.Frontier.ChargeRead

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks.Patch
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 1350000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot α β : ℕ} {r : Fin 3}
open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

variable (b : Zone j o lo hi pivot (enter j.s r + (visit j.s 0).gap) (leave j.s r))
open Live.Protection
include b
theorem outputMask (on : i < j.s.Q)  :
    row a j o lo hi (printFrom j.s r) i (Live.low resultSlot) =
      impulse j.s (Single.bit j.s (series a j o lo hi (lit j.s r))) i := by
  unfold impulse
  by_cases h : i = Banks.stem j.s
  · subst i;rw [ite_eq_left rfl,retainedPin a j b];rfl
  rw [ite_eq_right h];exact cleared a j b on h

theorem dataReady  :
    staged a j o lo hi (printFrom j.s r) (impulse j.s (Single.bit j.s (series a j o lo hi (lit j.s r)))) := by
  intro i ok
  have on := ok.trans_le (covered a j)
  obtain ⟨bstart,bactive,btime,bcopy,bdormant,bread,bwait,bwrite,bend,bcombine,bfull,bpay,bpos⟩ := sequence j.s r
  let endTime := printFrom j.s r + 2*j.s.Q - 1
  have rel : printFrom j.s r + 2*j.s.Q = endTime+1 := by unfold endTime;omega
  have left : printFrom j.s r ≤ endTime := by omega
  rw [rel]
  have owned : own Header.prepared := by unfold own Header.prepared;decide
  obtain ⟨q,v,l,h,call,age,w⟩ := riseAt a j b (d:=endTime) on owned (by omega) (by omega)
  have delivered := sendStep a j b (r:=r) on l h call (by omega) (by omega)
  rw [stageAction] at delivered
  rw [w,delivered _ owned rfl rfl,Parity.written]
  by_cases head : i ≤ Banks.stem j.s
  · rw [ite_eq_left head]
    have source : own (Live.low resultSlot) := Or.inl (by decide)
    change operand _ (none,Live.low resultSlot) = _
    rw [ground _ source rfl,(seenAt a j b on l h call).old]
    exact (fromWindow a j b on source (by omega) (by omega) (stableResult a j b on r)
      ⟨l.le,call.before.le.trans h⟩ (by omega) (by omega)).trans (outputMask a j b on)
  rw [ite_eq_right head,impulse,ite_eq_right (by omega)];rfl

theorem pulseWritten  :
    stripe a j (Slot.vote r.val) (row a j o lo hi (leave j.s r)) =
      (packet a j).code.encode (group a j (impulse j.s (Single.bit j.s (series a j o lo hi (lit j.s r))))) := by
  obtain ⟨bstart,bactive,btime,bcopy,bdormant,bread,bwait,bwrite,bend,bcombine,bfull,bpay,bpos⟩ := sequence j.s r
  conv_lhs => rw [←bwrite]
  exact writeSeries a j b (l:=Slot.vote r.val) (slotBound (some r)) (by omega) (by omega)
    (outputOps a j b r) (dataReady a j b)


end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
