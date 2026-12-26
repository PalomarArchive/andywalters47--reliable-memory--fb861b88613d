module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.ReceiptSide
public import Gacs.Paper.Frontier.FloorSeen
public import Gacs.Paper.Frontier.WorkBandExecution

/-! §§18–20.7. One actual run, with the very same early read supplying
the observation at the next level. A stopped latch on every unused
address is sufficient, but only the actual visible terminals are used. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post
variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)
  (e : j.Task)

def ViewAt (hi t : Time) :=
  j.sees (atMachine (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) hi) =
    j.sees (momentInput g j e t)

def Window : Prop :=
  ∀ e : j.Task, e.clearWork → Twenty.guarded j.r j.h e.x e.a true →
    Gated.Thin e → (∃ d, Gated.cleanSide e d) →
    ∃ hi, Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2) ∧
      e.u ∈ Set.Icc (seedAt j.s e.u) hi ∧
      seedAt j.s e.u+(lead j.s:Time)*j.s.high ≤ hi ∧ hi ≤ e.v ∧
      ∃ t, soon g j e t ∧ ViewAt g j e hi t

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
