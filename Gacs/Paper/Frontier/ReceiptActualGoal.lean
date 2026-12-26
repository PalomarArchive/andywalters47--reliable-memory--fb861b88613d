module

public import Gacs.Paper.Frontier.ReceiptCross
public import Gacs.Paper.Frontier.ReceiptRenewCalendar

/-! Use the real ending latch, without a noncyclic relay premise.
Every covered trigger can be consumed directly by the two directions.
A previously closed position need not supply a new trigger. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post Reserve Reserve.Mouth Channel
set_option maxRecDepth 3800
set_option maxHeartbeats 1700000
variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)

def terminal (cut : Time) : Channel.MapAt :=
  ⟨fun d _ _ => Preserve.doneAt j e.x cut d,
    fun d i _ => ((Post.memory j e.x i cut).latch.port d).adj⟩

def deadline (s : Level) := s.compute-4*s.Q

def crossings (hi cut : Time) (read : ℕ → Time) :=
  ∀ i, Preserve.watched j i →
    ((Post.memory j e.x i (seedAt j.s e.u)).latch.receiving = false ∧ read i = 0) ∨
      ∃ t, Post.closingRead j e.x (seedAt j.s e.u) hi i (read i) (read i) t ∧
        switch j.h (point j e.x i) t ∧ t ≤ cut

def lateBlock (hi cut : Time) :=
  Agenda j e.x (seedAt j.s e.u) hi (deadline j.s) cut ∧
    ∀ i, i < j.s.Q → heightAt j e.x i cut ≤ deadline j.s+3*j.s.Q+1

def Actual : Prop :=
  ∀ e : j.Task, e.clearWork → Twenty.guarded j.r j.h e.x e.a true →
    Gated.Thin e → (∃ d, Gated.cleanSide e d) →
    let lo := seedAt j.s e.u
    ∀ hi cut, Stretch j e.x lo hi (j.s.Q/2) → e.u ∈ Set.Icc lo hi →
      lo+(lead j.s:Time)*j.s.high ≤ hi → hi ≤ e.v → lateBlock g j e hi cut →
      (∀ i, Preserve.watched j i → (Post.memory j e.x i cut).latch.receiving = false) ∧
      ∀ read, crossings g j e hi cut read → overlap g j e (terminal g j e cut) read

/-- The floor specialization has no noncyclic-order premise and no
free calendar. Full receipt still requires on-time closure and the
joint source bound, including the mixed-period case. -/
def ActualGoal : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val),
    (j.startBirth → Actual g j → Window g j) ∧
    (j.n = 0 → Actual g j → Progress j ∧
      ∀ e : j.Task, e.clearWork → ∃ out, Run Assembly.receiver g e out)
end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
