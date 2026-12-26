module

public import Gacs.Paper.Frontier.BankLookup
public import Gacs.Paper.Frontier.BankTrim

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

theorem waiting (l : masked s r ≤ d) (h : d < reduceAt s r) :
    turn s r d i = {} := by
  have z : fetch s r + (2*s.Q+3*ranCost s) ≤ d := by rw [←Nat.add_assoc];exact l
  have start : fetch s r ≤ d := (Nat.le_add_right _ _).trans z
  have past : 2*s.Q+3*ranCost s ≤ d-fetch s r := by omega
  rw [pulled start h,Ribbon.requested,Recover.Receiver.chosen (by decide) (by decide)]
  exact Recover.Receiver.after past

theorem openedBefore (s : Level) (r : Fin 3) : enter s r ≤ masked s r := by
  exact (Nat.le_add_right (enter s r) (readStart (visit s 0))).trans ((Nat.le_add_right (fetch s r) (2*s.Q)).trans (Nat.le_add_right (lit s r) _))

include b
theorem locked (r : Fin 3) :
    row a j o lo hi (printFrom j.s r) (Banks.stem j.s) (Live.low resultSlot) =
    row a j o lo hi (masked j.s r) (Banks.stem j.s) (Live.low resultSlot) := by
  have p := sequence j.s r
  have bill := finished a j r
  have stop : printFrom j.s r ≤ leave j.s r := (Nat.le_add_right _ _).trans_eq p.write
  have ok : own (Live.low resultSlot) := Or.inl (by decide)
  have low : j.s.compute ≤ masked j.s r := bill.2.1.trans (Nat.le_add_right _ _)
  refine retained a j b (interior a j) ok low (stop.trans (p.endTime.trans p.combine))
    (bill.2.2.1.trans p.waiting).le ?_
  intro q v l h call first last
  have m := service a j b (p:=r) _ (interior a j) q v l h call
    ((openedBefore j.s r).trans first) (last.trans_le stop)
  rcases lt_or_ge (heightAt j o (Banks.stem j.s) q) (reduceAt j.s r) with w|w
  · rw [waiting first w] at m
    exact unchangedAt a j m ok ⟨rfl,rfl,rfl⟩
  rw [trimming w last,wipeRest,ite_eq_left rfl] at m
  exact unchangedAt a j m ok ⟨rfl,rfl,rfl⟩

theorem blankAt (on : i < j.s.Q) (ne : i ≠ Banks.stem j.s) (r : Fin 3) :
    row a j o lo hi (printFrom j.s r) i (Live.low resultSlot) = false := by
  have ok : own (Live.low resultSlot) := Or.inl (by decide)
  obtain ⟨bstart,bactive,btime,bcopy,bdormant,bread,bwait,bwrite,bend,bcombine,bfull,bpay,bpos⟩ := sequence j.s r
  have eq : printFrom j.s r-1+1 = printFrom j.s r := by omega
  obtain ⟨q,v,l,h,c,y,back⟩ := justAfter a j b (d:=printFrom j.s r-1) on ok
    (by omega) (by omega)
  rw [eq] at back
  have m := service a j b (p:=r) i on q v l h c (by omega) (by omega)
  rw [trimming (by omega) (by omega),wipeRest,ite_eq_right ne] at m
  rw [back,m _ ok rfl rfl];rfl

end
end Gacs.Paper.Frontier.WorkBand.Banks
