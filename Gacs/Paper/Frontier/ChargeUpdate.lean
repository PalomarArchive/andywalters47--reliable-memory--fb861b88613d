module

public import Gacs.Paper.Frontier.ChargeBand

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
open Ballots (beginAge)
variable {s : Level}

/-- The local projection needed between a paid write and the last read.
The neighbors here are the ones of the actual call. No good neighboring
cell, accurate peer tape, or intact colony is required. -/
structure Update (s : Level) (i d : ℕ) (x y : Memory) : Prop where
  rows : ∃ (z : Ten.Input View) (adv : Bool),
    z.center.head.member = true ∧ z.center.head.germ = false ∧
    z.center.head.addr = i ∧ z.center.head.age = d ∧ z.center.old = x ∧
    ∀ k < Live.Ribbon.count, y.narrow k = TailRails.result s (cfg s) z adv k
  off : ∀ r : Fin 3, beginAge s r + 14*s.Q ≤ d+2 →
    bank r y.votes % 4 =
      (if r = 2 ∧ d+1=s.process then choose x.votes else bank r x.votes) % 4

theorem update (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    (j : Stage a.design δ) {x y : j.L.S} (paid : Ten.allowed j.M.L j.M.Tr x y)
    (member : (j.cell x).2.kind = .member)
    (still : (j.cell y).2.kind = .member)
    (early : (j.cell x).2.core.val.age.val < j.s.U-1)
    (addr : (j.cell x).2.core.val.addr.val = i)
    (on : i < j.s.Q) (room : 400000000 ≤ j.s.plan.R) :
    Update j.s i (j.cell x).2.core.val.age.val
      (Caller.bank a.frame j.n x) (Caller.bank a.frame j.n y) := by
  obtain ⟨input,rfl,step⟩ := paid
  have alive : (a.frame.cell j.n y).2.kind.live := by
    change (j.cell y).2.kind.live
    rw [still];decide
  constructor
  · obtain ⟨p,⟨head,old⟩,rows⟩ := Caller.Field.preciseStep (n:=j.n) a step alive early.ne
    refine ⟨_,p,?_,?_,?_,?_,old,rows⟩
    · rw [head];exact decide_eq_true member
    · rw [head];exact decide_eq_false (show (j.cell input.center).2.kind ≠ .germ by rw [member];decide)
    · rw [head];exact addr
    · rw [head];rfl
  intro r last
  let d := (j.cell input.center).2.core.val.age.val
  let port := WorkBand.Orders.screen a.frame j.n input
  let x := Caller.bank a.frame j.n input.center
  have center : port.center = ⟨x.votes,Caller.Field.terminal a.frame j.n input.center,i,d⟩ := by
    have h := WorkBand.Orders.center (P:=a.frame) (n:=j.n) step
    rw [show Ballots.position a.frame j.n input.center = (i:ℤ) from addr] at h
    exact h
  have current : bank r (Caller.bank a.frame j.n y).votes % 4 =
      (if r = 2 ∧ d+1=j.s.process then choose x.votes
       else RoundCast.cast j.s (utility j.s.next) port r) % 4 := by
    have w := WorkBand.Orders.all (P:=a.frame) (n:=j.n) (sized a) step alive
    fin_cases r
    · exact w.2.1
    · exact w.2.2.1
    refine w.2.2.2.trans ?_
    change RoundCast.write j.s (utility j.s.next) port % 4 = _
    rw [RoundCast.write,center]
    simp only [Live.clock,decide_eq_true_eq,show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,true_and]
  rw [current]
  suffices RoundCast.cast j.s (utility j.s.next) port r = bank r x.votes by rw [this]
  change beginAge j.s r + 14*j.s.Q ≤ d+2 at last
  unfold RoundCast.cast
  simp only [center]
  split
  next h =>
    obtain ⟨op,cl⟩ := (Ballots.active j.s r room _).1 h
    rw [ite_eq_right (mt (Crossing.placed op cl i).1 (by omega)),
      ite_eq_right (mt (echoes op cl).1 last.not_gt)]
  · rfl
end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
