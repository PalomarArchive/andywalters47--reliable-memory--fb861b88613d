module

public import Gacs.Paper.Frontier.BankCut
public import Gacs.Paper.Frontier.BankRecovered

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable (b : Stretch j o lo hi pivot)
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

open Live.Protection
variable {s : Level} {x : Ten.Input j.U.S}

variable (arm : Crossing.received a j o lo hi false)
include b arm

theorem maskAt (on : i < j.s.Q) (r : Fin 3) :
    row a j o lo hi (printFrom j.s r) i (Live.low resultSlot) =
      impulse j.s (Banks.draw a j o lo hi) i := by
  unfold impulse
  by_cases h : i = Banks.stem j.s
  · subst i;rw [ite_eq_left rfl,locked a j b r,recoveredDraw a j b arm r]
  rw [ite_eq_right h];exact blankAt a j b on h r

theorem readyAt (r : Fin 3) :
    staged a j o lo hi (printFrom j.s r) (impulse j.s (Banks.draw a j o lo hi)) := by
  intro i ok
  have on := ok.trans_le (covered a j)
  obtain ⟨bstart,bactive,btime,bcopy,bdormant,bread,bwait,bwrite,bend,bcombine,bfull,bpay,bpos⟩ := sequence j.s r
  let endTime := printFrom j.s r + 2*j.s.Q - 1
  have rel : printFrom j.s r + 2*j.s.Q = endTime+1 := by unfold endTime;omega
  have left : printFrom j.s r ≤ endTime := by omega
  rw [rel]
  have owned : own Header.prepared := by unfold own Header.prepared;decide
  obtain ⟨q,v,l,h,call,age,w⟩ := justAfter a j b (d:=endTime) on owned (by omega) (by omega)
  have delivered := sentStage a j b (r:=r) on l h call (by omega) (by omega)
  rw [stageAction] at delivered
  rw [w,delivered _ owned rfl rfl,Parity.written]
  by_cases head : i ≤ Banks.stem j.s
  · rw [ite_eq_left head]
    have source : own (Live.low resultSlot) := Or.inl (by decide)
    change operand _ (none,Live.low resultSlot) = _
    rw [ground _ source rfl,(observed a j b on l h call).old]
    exact (within a j b on source (by omega) (by omega) (steady a j b on r)
      ⟨l.le,call.before.le.trans h⟩ (by omega) (by omega)).trans (maskAt a j b arm on r)
  rw [ite_eq_right head,impulse,ite_eq_right (by omega)];rfl

theorem voted (r : Fin 3) :
    stripe a j (Slot.vote r.val) (row a j o lo hi (leave j.s r)) =
      (packet a j).code.encode (group a j (impulse j.s (Banks.draw a j o lo hi))) := by
  obtain ⟨bstart,bactive,btime,bcopy,bdormant,bread,bwait,bwrite,bend,bcombine,bfull,bpay,bpos⟩ := sequence j.s r
  rw [←bwrite]
  exact encoded a j b (l:=Slot.vote r.val) (slotBound (some r)) (by omega) (by omega)
    (printer a j b r) (readyAt a j b arm r)

#print axioms voted

end
end Gacs.Paper.Frontier.WorkBand.Banks
