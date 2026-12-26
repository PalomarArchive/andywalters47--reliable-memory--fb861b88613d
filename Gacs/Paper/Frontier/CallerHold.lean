module

public import Gacs.Paper.Frontier.CallerBallot
public import Gacs.Paper.Uniform.LiveCallerKeep

/-! §19.12 at the physical base. The unflagged old center feeds the public program. The new serialized page supplies the exact four scalar coordinates read by the transfer law, including the redundant rail. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


def controls (P : Tower) (n : ℕ) (x y : (P.floor n).S) :=
  Live.Caller.Rails (P.lev n) (P.cell n x).2 (P.cell n y).2
    (bank P n x).narrow (bank P n y).narrow

variable {i : Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z)
include step

theorem baseRails (mode : P.jobs.mode = .guarded) (fee : calendarFee P.jobs.setup ≤ P.plan.R) : controls P 0 i.center z := by
  let q := neighborhood P.low (triple P i)
  let b := (Physical.switch P.jobs q).effect.mail
  let c := b.votes.localBits
  have real : ∀ k < Live.Ribbon.count,
      (bank P 0 z).narrow k = (Physical.switch P.jobs q).effect.mail.narrow k := by
    rw [baseMemory step]
    exact (Store.read_fields P.low c b).2.2.2
  rw [controls,baseControl step,Tower.cell,bank,oldTag step]
  exact Live.Caller.writes (Physical.config P.low P.jobs) P.jobs.codec (Physical.old q) mode fee real


end
end Gacs.Paper.Frontier.Caller

