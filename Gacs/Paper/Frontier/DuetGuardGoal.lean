module

public import Gacs.Paper.Frontier.ReceiptSide
public import Gacs.Paper.Frontier.DuetWords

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

/-- On a task struck in its central guard, the wide guard holds and
any wide hit comes less than 15 lower dwells from every direct hit. -/
def GuardGoal : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    e.Struck → Twenty.guarded j.r j.h e.x e.a true ∧ Gated.Near e

/-- If direct hits are all after a dry record, the entire wider
receipt band up to twelve dwells before its end is clean. -/
def PrefixGoal : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    e.Struck → ∀ b : Time, (∀ w, smudge j.s j.L j.h e.x e.a w → b+3*j.s.high < w) →
    ∀ z w, w+12*j.s.high ≤ b → ¬hitAt j.s j.L j.h e.x e.a true z w

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

