module

public import Gacs.Paper.Frontier.DuetLateWriter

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

/-- Only one individual read and re-encode interval is required,
even if the rest of Legalize is interrupted. -/
def SingleGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val}
      (o : ℤ) {a b : Time} {c : ℕ → ℕ → Time} {pivot} (h : Fin 6) (v : Fin 3),
    Serving.Deck j o a b pivot (readAge j.s h v) →
    Serving.Bounded j o a b c (readAge j.s h v) (stored j.s h v) →
    let A := Ribbon.receiver305 g
    Ribbon.wordAt (checks j.s) (degree j.s A.degree) (Slot.check v.val)
      (Serving.snap j o c (stored j.s h v)) =
    Ribbon.canonical A.scale (Ribbon.readBand (A.headerWidth j.n) (bank h)
      (Serving.snap j o c (readAge j.s h v)))

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

