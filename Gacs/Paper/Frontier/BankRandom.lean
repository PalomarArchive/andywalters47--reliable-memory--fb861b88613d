module

public import Gacs.Paper.Frontier.BankMemo
public import Gacs.Paper.Frontier.BankMounted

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

def draw (o : ℤ) (lo hi : Time) :=
  (Crossing.memory a j o 0
    (Caller.Field.moment a j o lo hi 0 (start j.s none))).retained

def through (s : Level) := start s none + 2*s.Q

theorem span (s : Level) (room : 400000000 ≤ s.plan.R) :
    s.compute ≤ start s none ∧ through s + 2*s.Q ≤ s.process := by
  have round := paid s room none
  have h : 2*s.Q ≤ Pulse.fee s := by simp only [Pulse.fee,Visit.code];omega
  unfold through;omega

private theorem steady {s : Level} (room : 400000000 ≤ s.plan.R)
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

include b
theorem still : Loading.Serving.fixed j o lo hi 0 (start j.s none) (through j.s)
    (fun y => (Caller.bank a.frame j.n y).retained) := by
  intro q v l h call first last
  have on : 0 < j.s.Q := by have := (stages j.s).1;omega
  have m := observed a j b on l h call
  have live : (j.cell (j.h (point j o 0) v)).2.kind = .member :=
    ((b.strip.rows v ⟨l.le.trans call.before.le,h⟩).2.2 _ on).2
  have e := Memo.flagStep (n:=j.n) a call.called
    (show (j.cell (j.h (point j o 0) v)).2.kind.live by rw [live];decide)
    (Ballot.notCut b.strip on b.time _ ⟨l.le,call.before.le.trans h⟩).ne
  refine (congrArg Prod.snd e).trans ?_
  refine (steady b.room first last _ m.member m.addr m.day).trans ?_
  rw [m.old]

theorem current (dt : t ∈ Set.Icc lo hi)
    (first : start j.s none ≤ heightAt j o 0 t) (last : heightAt j o 0 t < through j.s) :
    (Crossing.memory a j o 0 t).retained = draw a j o lo hi := by
  have on : 0 < j.s.Q := by have := (stages j.s).1;omega
  have start₀ := span j.s b.room
  have rel := Crossing.relative j.s
  let obs := dates a j b
  have ix := obs.cut 0 on (through j.s) (by omega) (by omega)
  have firstAt := beforeAt (fullDeck b) obs on start₀.1 (by omega) dt first
  have stop : t ≤ Caller.Field.moment a j o lo hi 0 (through j.s) := by
    by_contra! past
    have hot := b.heated on ix.1.1 ix.1.2 (by omega)
    exact last.not_ge (ix.2.1.symm.le.trans (b.strip.monotone on hot.le past.le dt.2))
  exact unchanged (fullDeck b) obs on start₀.1 (by omega : through j.s ≤ Crossing.tallyAt j.s)
    (still a j b) firstAt stop (by omega)

end
end Gacs.Paper.Frontier.WorkBand.Banks
