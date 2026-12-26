module

public import Gacs.Paper.Frontier.CrossingInduct
public import Gacs.Paper.Frontier.GuardPrintTag
public import Gacs.Paper.Frontier.WorkBandLink

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Crossing
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi u t w : Time}
    {i k pivot : ℕ} {r : Fin 3}


open RoundCast
open Ballots (beginAge endAge hops nextPitch closer)

def port (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    (j : Stage a.design δ) (o : ℤ) (i : ℕ) (d : Time) :=
  WorkBand.Orders.screen a.frame j.n (portsAt j o i d)

variable (b : Stretch j o lo hi pivot)
include b

theorem input (on : i < j.s.Q) (date : u ∈ Set.Icc lo hi)
    (call : Gap15.producedAt j.A (point j o i) u t) :
    (port a j o i u).center =
      ⟨(memory a j o i u).votes, Caller.Field.terminal a.frame j.n (j.h (point j o i) u),
        i, heightAt j o i u⟩ := by
  have h := WorkBand.Orders.center (P:=a.frame) (n:=j.n)
    (i:=portsAt j o i u) (z:=j.h (point j o i) t) call
  have p : Ballots.position a.frame j.n (portsAt j o i u).center = (i:ℤ) :=
    (b.identified on date).2
  rw [p] at h
  exact h

theorem neighbor (inside : t ∈ Set.Icc lo hi) (edge : Bool)
    (here : i < j.s.Q) (there : k < j.s.Q)
    (spot : Gap15.near j.A (point j o i) edge = point j o k) :
    ((port a j o i t).side edge).old = (memory a j o k t).votes := by
  have h := ((b.period 0).port here there inside spot).1
  have c : (a.frame.cell j.n ((portsAt j o i t).side edge)).2.kind = .member := by
    rw [h]
    exact (b.identified there inside).1
  have m := WorkBand.Orders.side (P:=a.frame) (n:=j.n) (portsAt j o i t) edge c
  rw [h] at m
  exact m

theorem toward (inside : t ∈ Set.Icc lo hi) (on : i < j.s.Q)
    (source : Wave.mouth j.s < j.s.Q) (diff : i ≠ Wave.mouth j.s) :
    ((port a j o i t).side (decide ((i:ℤ) < (Wave.mouth j.s:ℤ)))).old =
      (memory a j o (nextPitch i (Wave.mouth j.s)) t).votes := by
  apply neighbor b inside _ on (closer diff on source).1
  unfold nextPitch
  split
  · rw [decide_eq_true (by omega)]
    exact (j.pitch_next o _).1
  rw [decide_eq_false (by omega)]
  obtain _|i := i
  · omega
  exact (j.pitch_next o _).2

/-- The old-state command vote overrides bank 2 on every closing
call, including calls outside the three integer-quotient rounds. -/
theorem bankStep (on : i < j.s.Q) (prior : u ∈ Set.Icc lo hi)
    (next : t ∈ Set.Icc lo hi) (call : Gap15.producedAt j.A (point j o i) u t)
    (r : Fin 3) :
    bank r (memory a j o i t).votes % 4 =
      (if r = 2 ∧ heightAt j o i u + 1 = j.s.process then
        choose (memory a j o i u).votes
      else RoundCast.cast j.s (utility j.s.next) (port a j o i u) r) % 4 := by
  have alive : (a.frame.cell j.n (j.h (point j o i) t)).2.kind.live := by
    have m : (a.frame.cell j.n (j.h (point j o i) t)).2.kind = .member :=
      (b.identified on next).1
    rw [m];decide
  have step := WorkBand.Orders.all (P:=a.frame) (n:=j.n) (i:=portsAt j o i u)
    (z:=j.h (point j o i) t) (sized a) call alive
  fin_cases r
  · exact step.2.1
  · exact step.2.2.1
  · refine step.2.2.2.trans ?_
    change RoundCast.write j.s (utility j.s.next) (port a j o i u) % 4 = _
    rw [RoundCast.write,input b on prior call]
    simp only [Live.clock,decide_eq_true_eq, show (⟨2,by decide⟩ : Fin 3) = 2 from rfl, true_and]

end
end Gacs.Paper.Frontier.WorkBand.Crossing
