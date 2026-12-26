module

public import Gacs.Paper.Frontier.ChargePrint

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
open Live.Recover
theorem readAtPass : Single.readJob j.s (series a j o lo hi (lit j.s r)) := by
  refine Ribbon.decoder_plays (s:=j.s) (x:=series a j o lo hi (lit j.s r)) (t:=0)
    (d:=Receiver.out resultSlot) (l:=Slot.buffer) a.scale a.width ?_
  obtain ⟨bstart,bactive,btime,bcopy,bdormant,bread,bwait,bwrite,bend,bcombine,bfull,bpay,bpos⟩ := sequence j.s r
  have m := finished a j r
  refine seriesSteps a j b (n:=lit j.s r) (u:=ranCost j.s)
    (job:=Ribbon.clipped j.s (Recover.panel j.s Access.fixed) Slot.buffer (Receiver.out resultSlot))
    (paidOps a j b (p:=r)) (bcopy.le.trans m.1) m.2.2.2
    ((Nat.le_add_right _ _).trans (bcopy.le.trans m.1)) m.2.2.2 ?_ ?_
  · exact fun z _ => Ribbon.clippedSafe (s:=j.s) (d:=Receiver.out resultSlot) (l:=Slot.buffer)
      a.scale a.width (a.headerWidth j.n) (by decide) (Receiver.below (by decide)) z
  exact fun _ h _ _ lo hi => fireOnce m.2.2.1 h lo hi

theorem retainedPin :
    row a j o lo hi (printFrom j.s r) (Banks.stem j.s) (Live.low resultSlot) =
    row a j o lo hi (masked j.s r) (Banks.stem j.s) (Live.low resultSlot) := by
  have p := sequence j.s r
  have bill := finished a j r
  have stop : printFrom j.s r ≤ leave j.s r := (Nat.le_add_right _ _).trans_eq p.write
  have ok : own (Live.low resultSlot) := Or.inl (by decide)
  have low : enter j.s r + (visit j.s 0).gap ≤ masked j.s r :=
    p.copying.le.trans (bill.1.trans (Nat.le_add_right _ _))
  refine keptUntil a j b (interior a j) ok low stop
    (bill.2.2.1.trans p.waiting).le ?_
  intro q v l h call first last
  have m := paidOps a j b (p:=r) _ (interior a j) q v l h call
    ((openedBefore j.s r).trans first) (last.trans_le stop)
  rcases lt_or_ge (heightAt j o (Banks.stem j.s) q) (reduceAt j.s r) with w|w
  · rw [waiting first w] at m
    exact unchangedAt a j m ok ⟨rfl,rfl,rfl⟩
  rw [trimming w last,wipeRest,ite_eq_left rfl] at m
  exact unchangedAt a j m ok ⟨rfl,rfl,rfl⟩

theorem cleared (on : i < j.s.Q) (ne : i ≠ Banks.stem j.s) :
    row a j o lo hi (printFrom j.s r) i (Live.low resultSlot) = false := by
  have ok : own (Live.low resultSlot) := Or.inl (by decide)
  obtain ⟨bstart,bactive,btime,bcopy,bdormant,bread,bwait,bwrite,bend,bcombine,bfull,bpay,bpos⟩ := sequence j.s r
  have eq : printFrom j.s r-1+1 = printFrom j.s r := by omega
  obtain ⟨q,v,l,h,c,y,back⟩ := riseAt a j b (d:=printFrom j.s r-1) on ok
    (by omega) (by omega)
  rw [eq] at back
  have m := paidOps a j b (p:=r) i on q v l h c (by omega) (by omega)
  rw [trimming (by omega) (by omega),wipeRest,ite_eq_right ne] at m
  rw [back,m _ ok rfl rfl];rfl

end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
