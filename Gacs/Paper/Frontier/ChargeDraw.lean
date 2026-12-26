module

public import Gacs.Paper.Frontier.ChargePrepare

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

variable {s : Level}
private theorem steadyDraw {s : Level} (room : 400000000 ≤ s.plan.R)
    (first : start s none ≤ d) (last : d < through s)
    (x : View) (mem : x.head.member = true) (addr : x.head.addr = ↑(0 : ℕ))
    (age : x.head.age = d) :
    (Live.sample ⟨s,x.head.addr,305⟩ x).2 = x.old.retained := by
  have f := size s room
  have g : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit;omega
  unfold through at last
  simp only [start,openAt] at first last
  obtain ⟨rnd,tick,on⟩ := clock s 2 (d:=d) (by omega) (by omega)
  have w : (Live.clock s d).unit = Eval.unit s := rfl
  have off : (Live.clock s d).tick ≠ 3*(Live.clock s d).unit+1+Pulse.fee s := by omega
  have done : ¬(Live.clock s d).tick < (Live.clock s d).unit := by omega
  rw [Live.sample,age]
  simp only [addr,Nat.cast_zero,mem,Bool.not_true,bne_self_eq_false,Bool.or_self,
    Bool.false_eq_true,ite_false,on,rnd,decide_eq_false done,Bool.and_false,
    show (⟨s,0,305⟩ : Visit).code = Pulse.fee s from rfl,beq_eq_false_iff_ne.mpr off,
    Bool.false_and]

variable (b : Working j o lo hi pivot 2)
include b
theorem heldDraw : Loading.Serving.fixed j o lo hi 0 (start j.s none) (through j.s)
    (fun y => (Caller.bank a.frame j.n y).retained) := by
  intro q v l h call first last
  have on : 0 < j.s.Q := by have := (stages j.s).1;omega
  have m := seenAt a j b on l h call
  have live : (j.cell (j.h (point j o 0) v)).2.kind = .member :=
    ((b.strip.rows v ⟨l.le.trans call.before.le,h⟩).2.2 _ on).2
  have e := Memo.flagStep (n:=j.n) a call.called
    (show (j.cell (j.h (point j o 0) v)).2.kind.live by rw [live];decide)
    (Ballot.notCut b.strip on b.time _ ⟨l.le,call.before.le.trans h⟩).ne
  refine (congrArg Prod.snd e).trans ?_
  refine (steadyDraw b.room first last _ m.member m.addr m.day).trans ?_
  rw [m.old]

theorem steadyAt (dt : t ∈ Set.Icc lo hi)
    (first : start j.s none ≤ heightAt j o 0 t) (last : heightAt j o 0 t < through j.s) :
    (Crossing.memory a j o 0 t).retained = draw a j o lo hi := by
  have on : 0 < j.s.Q := by have := (stages j.s).1;omega
  have l : openAt j.s 2 ≤ start j.s none := Nat.le_add_right _ _
  have bound : through j.s ≤ openAt j.s 2 + 2 * Pulse.fee j.s := by
    simp only [through,start]
    have h : 2*j.s.Q ≤ Pulse.fee j.s := by simp only [Pulse.fee,Visit.code];omega
    omega
  have ahead : start j.s none ≤ through j.s := Nat.le_add_right _ _
  let obs := ticks a j b
  have ix := obs.cut 0 on (through j.s) (by omega) (by omega)
  have firstAt := beforeAt b.toDeck obs on l (by omega) dt first
  have stop : t ≤ Caller.Field.moment a j o lo hi 0 (through j.s) := by
    by_contra! past
    have hot := b.heated on ix.1.1 ix.1.2 (by omega)
    exact last.not_ge (ix.2.1.symm.le.trans (b.strip.monotone on hot.le past.le dt.2))
  exact unchanged b.toDeck obs on l bound
    (heldDraw a j b) firstAt stop (by omega)

end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
