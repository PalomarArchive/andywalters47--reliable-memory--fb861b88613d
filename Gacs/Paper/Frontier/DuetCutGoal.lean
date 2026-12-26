module

public import Gacs.Paper.Frontier.DuetContinuous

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

open Live.Parity
/-- All three inputs are physical canonical codewords at the end
of Legalize, under only the bounded early service interval. -/
def CutWordGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val}
      (o : ℤ) {a b : Time} {c : ℕ → ℕ → Time} {pivot},
    Serving.Deck j o a b pivot (Legal.enter j.s) →
    Serving.Bounded j o a b c (Legal.enter j.s) (Warp.ready (localVisit j.s 0)) →
    ∀ y : Fin 3,
      let A := Ribbon.receiver305 g
      let final := Serving.snap j o c (Warp.ready (localVisit j.s 0))
      Ribbon.wordAt (checks j.s) (degree j.s A.degree) (sourceRail y) final =
        Ribbon.canonical A.scale (Ribbon.readBand (A.headerWidth j.n) (sourceRail y)
          (Serving.snap j o c (Legal.enter j.s)))

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

