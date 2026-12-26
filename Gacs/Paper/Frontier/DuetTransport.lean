module

public import Gacs.Paper.Frontier.DuetIntact
public import Gacs.Paper.Frontier.DuetCut

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {z : Record e 0} {p : Record e r}

theorem transport (first : fitsSix e s 0 z) (next : fitsSix e s r p)
    (y : Fin 3) : p.before y =
    Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) (sourceRail y)
      (Serving.snap j e.x z.dates (enter j.s)) := by
  let A := Ribbon.receiver305 g
  obtain ⟨deck,obs⟩ := reserve z
  have previous := corrected g e.x deck obs y
  dsimp only at previous
  refine (Ribbon.idempotent (s:=j.s) A.scale (A.headerWidth j.n) _ ?_).1
  erw [← previous]
  apply burst_apart (β:=2) (t:=2)
  obtain ⟨scar,keep⟩ := Curtain.run (j:=j) (e:=(completed e).window) A.scale A.margins.smallGap A.width s.above
  refine ⟨scar,?_⟩
  intro b neq
  by_contra bad
  have away : Twenty.outside scar b.val := fun n w => bad ⟨n,w⟩
  apply neq
  funext d
  let w := RS.width (degree j.s A.degree)
  have span : w = 54*j.s.P := Height.width j.s A.scale
  have fits : d.val < 54*j.s.P := d.isLt.trans_eq span
  have top : b.val < Height.checks j.s + 8 := b.isLt
  have through : z.b < s.summit := first.2.2.1.trans_lt (s.compute 0).right.hi
  have dry : ¬risk (completed e).window z.a z.b := by
    rw [first.2.1,first.2.2.1]
    exact first.2.2.2
  have run := keep b.val away top d.val fits z.a z.b z.within.1 (runway first) through dry
  have small : 54*j.s.P*b.val + d.val < j.s.Q := by
    have bound := Nat.mul_le_mul_right (54*j.s.P) top
    rw [Nat.succ_mul,Nat.mul_comm b.val] at bound
    exact (Nat.add_lt_add_left fits _).trans_le (bound.trans (Height.header j.s A.scale))
  dsimp only [Ribbon.wordAt]
  rw [show RS.width (degree j.s A.degree) * b.val = 54*j.s.P*b.val from congrArg (· * b.val) span]
  split
  · exact intact first next run small y false
  exact intact first next run small y true

#print axioms transport

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

