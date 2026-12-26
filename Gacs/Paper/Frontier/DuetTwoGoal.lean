module

public import Gacs.Paper.Frontier.DuetSingle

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

def endPad (s : Level) (h : Fin 6) (v : Fin 3) :=
  writeAge s h v + (localVisit s 0).code + 2*s.Q

/-- The actual calls of one isolated accepted recheck, with dates
indexed by the real address and age. -/
structure Round (e : j.Task) (s : Six.Schedule (completed e).window) (h : Fin 6) (v : Fin 3) where
  a : Time
  b : Time
  c : ℕ → ℕ → Time
  left : Gate (completed e).window s.pivot s.summit (startRead j.s h v) a
  right : Gate (completed e).window s.pivot s.summit (endPad j.s h v) b
  spaced : a + 62000000*j.s.high < b
  dry : ¬ risk (completed e).window a b
  deck : Serving.Deck j e.x a b s.pivot (readAge j.s h v)
  dates : Serving.Bounded j e.x a b c (readAge j.s h v) (stored j.s h v)

/-- For each bank rewrite at least two of its three check
computations have complete physical reads and writes. -/
def TwoGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    (s : Six.Schedule (completed e).window) (h : Fin 6),
    ∃ skip : Fin 3, ∀ v, v ≠ skip → Nonempty (Round e s h v)

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

