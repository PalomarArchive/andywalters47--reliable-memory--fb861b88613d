module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.CrossingApplied
public import Gacs.Paper.Frontier.BankForecast
public import Gacs.Paper.Frontier.DepositDatum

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

open Cycle.Deposit

/-- #4632 §§19.7,19.11–12. Both separate physical banks, sampled at
the common date before tally. No claim about unchecked padding. -/
def present (o : ℤ) (d : Time) (z : j.U.S) : Prop :=
  rail a j o d markedSlot = (packet a j).code.encode (Cycle.Deposit.body a j z) ∧
  ∀ r : Fin 3, rail a j o d (Slot.vote r.val) = (packet a j).code.encode (Cycle.Deposit.pulse a j z)

/-- Intended consumer Finish.encoded and thus the surviving capture
in finishIsland and waitTrace. All three votes use the same toss. -/
def Target : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi : Time} {pivot : ℕ}
    {x : Ten.Input j.U.S},
    Stretch j o lo hi pivot → Two j o lo hi x → j.proper x →
    x.center.2.1.kind ≠ .vac → (j.U.Tr x).1.kind ≠ .vac →
    let z : j.U.S := (Finish.toss a j o lo hi, j.U.Tr x)
    (∀ d ∈ Set.Icc lo hi, Crossing.available a j o d → present a j o d z) ∧
    ∀ t, Caller.Clip j o lo hi t pivot → Nineteen.captures j.r j.h o t →
      Ribbon.encoded (p:=a.frame) (n:=j.n) a.scale (block j.s j.L j.h o t) z

end
end Gacs.Paper.Frontier.WorkBand.Banks
