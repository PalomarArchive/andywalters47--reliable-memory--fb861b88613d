module

public import Gacs.Paper.Frontier.ChargeInduct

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

open RoundCast Crossing
open Ballots (beginAge endAge hops nextPitch closer)
variable {B : Prop}

variable (b : Pass j o lo hi pivot r B)
include b

theorem updateView (on : i < j.s.Q) (date : u ∈ Set.Icc lo hi)
    (call : Gap15.producedAt j.A (point j o i) u t) :
    (port a j o i u).center =
      ⟨(memory a j o i u).votes, Caller.Field.terminal a.frame j.n (j.h (point j o i) u),
        i, heightAt j o i u⟩ := by
  have h := WorkBand.Orders.center (P:=a.frame) (n:=j.n)
    (i:=portsAt j o i u) (z:=j.h (point j o i) t) call
  have p : Ballots.position a.frame j.n (portsAt j o i u).center = (i:ℤ) :=
    (b.passage.identified on date).2
  rw [p] at h
  exact h

theorem adjacentBank (inside : t ∈ Set.Icc lo hi) (edge : Bool)
    (here : i < j.s.Q) (there : k < j.s.Q)
    (spot : Gap15.near j.A (point j o i) edge = point j o k) :
    ((port a j o i t).side edge).old = (memory a j o k t).votes := by
  have h := (b.port here there inside spot).1
  have c : (a.frame.cell j.n ((portsAt j o i t).side edge)).2.kind = .member := by
    rw [h]
    exact (b.passage.identified there inside).1
  have m := WorkBand.Orders.side (P:=a.frame) (n:=j.n) (portsAt j o i t) edge c
  rw [h] at m
  exact m

theorem routed (inside : t ∈ Set.Icc lo hi) (on : i < j.s.Q)
    (source : Wave.mouth j.s < j.s.Q) (diff : i ≠ Wave.mouth j.s) :
    ((port a j o i t).side (decide ((i:ℤ) < (Wave.mouth j.s:ℤ)))).old =
      (memory a j o (nextPitch i (Wave.mouth j.s)) t).votes := by
  apply adjacentBank b inside _ on (closer diff on source).1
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
theorem onStep (on : i < j.s.Q) (prior : u ∈ Set.Icc lo hi)
    (next : t ∈ Set.Icc lo hi) (call : Gap15.producedAt j.A (point j o i) u t)
    (p : Fin 3) :
    bank p (memory a j o i t).votes % 4 =
      (if p = 2 ∧ heightAt j o i u + 1 = j.s.process then
        choose (memory a j o i u).votes
      else RoundCast.cast j.s (utility j.s.next) (port a j o i u) p) % 4 := by
  have alive : (a.frame.cell j.n (j.h (point j o i) t)).2.kind.live := by
    have m : (a.frame.cell j.n (j.h (point j o i) t)).2.kind = .member :=
      (b.passage.identified on next).1
    rw [m];decide
  have step := WorkBand.Orders.all (P:=a.frame) (n:=j.n) (i:=portsAt j o i u)
    (z:=j.h (point j o i) t) (sized a) call alive
  fin_cases p
  · exact step.2.1
  · exact step.2.2.1
  · refine step.2.2.2.trans ?_
    change RoundCast.write j.s (utility j.s.next) (port a j o i u) % 4 = _
    rw [RoundCast.write,updateView b on prior call]
    simp only [Live.clock,decide_eq_true_eq, show (⟨2,by decide⟩ : Fin 3) = 2 from rfl, true_and]

/-- Gathering only needs the low bit of the next cell's bank. -/
theorem takeBit (on : i < j.s.Q) (day : u ∈ Set.Icc lo hi)
    (out : t ∈ Set.Icc lo hi) (call : Gap15.producedAt j.A (point j o i) u t)
    (start : beginAge j.s r ≤ heightAt j o i u)
    (early : heightAt j o i u + 2 < beginAge j.s r + 4*j.s.Q + 2*i)
    (d : Wave.mouth j.s ≤ i) (small : i ≤ Wave.mouth j.s + 1) :
    bank r (memory a j o i t).votes % 4 =
      ((Caller.Field.terminal a.frame j.n (j.h (point j o i) u)).toNat +
      2 * (bank r ((port a j o i u).side true).old % 2^(Store.wide j.s - 1))) % 4 := by
  have := roomFor j.s r b.passage.room
  have limit := (Ballots.spanSize j.s r b.passage.room).2.2
  have endTime : heightAt j o i u < Ballots.endAge j.s r := by omega
  have notClose : ¬(r = 2 ∧ heightAt j o i u + 1 = j.s.process) := by omega
  have capture := (Ballots.active _ r b.passage.room _).2 ⟨start,endTime⟩
  have lim : i < Wave.mouth j.s + Store.wide j.s := by
    have := WorkBand.Orders.width j.s;omega
  have incl : (Wave.mouth j.s:ℤ) ≤ i ∧ (i:ℤ) < (Wave.mouth j.s + Store.wide j.s : ℕ) :=
    ⟨by omega,by omega⟩
  rw [onStep b on day out call r,ite_eq_right notClose]
  unfold RoundCast.cast
  simp only [updateView b on day call,capture,ite_true,ite_eq_left ((placed start endTime i).2 early),
    show payloadStart j.s (utility j.s.next) = Wave.mouth j.s from rfl]
  have inner : (Wave.mouth j.s:ℤ) ≤ i ∧ (i:ℤ) <
      (Wave.mouth j.s + (Live.simulated j.s (utility j.s.next)).orderBits : ℕ) := incl
  rw [ite_eq_left inner]
  rfl

theorem nearer (on : i < j.s.Q) (day : u ∈ Set.Icc lo hi)
    (out : t ∈ Set.Icc lo hi) (call : Gap15.producedAt j.A (point j o i) u t)
    (priorEnd : beginAge j.s r + 4*j.s.Q + 2*i ≤ heightAt j o i u + 2)
    (fresh : heightAt j o i u + 2 < beginAge j.s r + 14*j.s.Q) :
    bank r (memory a j o i t).votes % 4 =
      (if i = Wave.mouth j.s then bank r (memory a j o i u).votes
       else bank r ((port a j o i u).side (decide ((i:ℤ) < (Wave.mouth j.s:ℤ)))).old) % 4 := by
  have := roomFor j.s r b.passage.room
  have := (stages j.s).1
  have limit := (Ballots.spanSize j.s r b.passage.room).2.2
  have endTime : heightAt j o i u < Ballots.endAge j.s r := by omega
  have start : beginAge j.s r ≤ heightAt j o i u := by omega
  have notClose : ¬(r = 2 ∧ heightAt j o i u + 1 = j.s.process) := by omega
  have capture := (Ballots.active _ r b.passage.room _).2 ⟨start,endTime⟩
  rw [onStep b on day out call r,ite_eq_right notClose]
  unfold RoundCast.cast
  simp only [updateView b on day call,capture,ite_true,
    ite_eq_right (mt (placed start endTime i).1 priorEnd.not_gt),
    ite_eq_left ((echoes start endTime).2 fresh),
    show payloadStart j.s (utility j.s.next) = Wave.mouth j.s from rfl,
    beq_iff_eq, Nat.cast_inj]

theorem offWave (on : i < j.s.Q) (day : u ∈ Set.Icc lo hi)
    (out : t ∈ Set.Icc lo hi) (call : Gap15.producedAt j.A (point j o i) u t)
    (old : beginAge j.s r + 14*j.s.Q ≤ heightAt j o i u + 2) :
    bank r (memory a j o i t).votes % 4 =
      (if r = 2 ∧ heightAt j o i u + 1 = j.s.process then
        choose (memory a j o i u).votes else bank r (memory a j o i u).votes) % 4 := by
  rw [onStep b on day out call r]
  suffices RoundCast.cast j.s (utility j.s.next) (port a j o i u) r =
      bank r (memory a j o i u).votes by rw [this]
  unfold RoundCast.cast
  simp only [updateView b on day call]
  split
  next h =>
    obtain ⟨op,cl⟩ := (Ballots.active j.s r b.passage.room _).1 h
    rw [ite_eq_right (mt (placed op cl i).1 (by omega)),ite_eq_right (mt (echoes op cl).1 old.not_gt)]
  · rfl

end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
