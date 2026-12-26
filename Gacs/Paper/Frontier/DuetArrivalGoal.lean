module

public import Gacs.Paper.Frontier.DuetPast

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


/-- A direct hit before capture cannot obstruct initial Compute.
No assumption about the preceding work period. -/
def NotEarly (e : j.Task) (s : Six.Schedule (completed e).window) :=
  ∀ w, (completed e).window.impact w → s.cb 0 + 3*j.s.high < w

def HomeWithoutEarly : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    (s : Six.Schedule (completed e).window) {r : Fin 3} (p : Record e r),
    j.startBirth → fitsSix e s r p → NotEarly e s →
    p.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.x e.u)

def DryFirst : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    (s : Six.Schedule (completed e).window), NotEarly e s →
    ¬risk (completed e).window (s.ca 0) (s.cb 0)

/-- Before a later strike the physical strip begins at capture.
No final-age assumption is used. -/
def EarlyGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    (s : Six.Schedule (completed e).window)
    (z : Record e 0), fitsSix e s 0 z →
    j.startBirth → NotEarly e s →
    j.RimStrip e.x e.u z.b s.pivot ∧ e.u+j.s.high ≤ z.b

/-- If the island is later than the first pass, every selected
Compute run reads precisely the captured home letter. -/
def ArrivalGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    (s : Six.Schedule (completed e).window) {r : Fin 3}
    (z : Record e 0) (p : Record e r), j.startBirth → fitsSix e s 0 z → fitsSix e s r p →
    NotEarly e s →
    p.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.x e.u)

/-- One physical utility bit persists across member calls up to
the first entry to Legalize, including idle calls. -/
def ArrivalBitGoal : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {o : ℤ} {u v : Time}
    {i : ℕ} (bit : Bool), u ≤ v → i < j.s.Q →
    MemberRun j.A (point j o i) u v →
    (∀ t ∈ Set.Ico u v, heightAt j o i t < enter j.s ∧
      (j.cell (j.h (point j o i) t)).2.core.val.addr.val = i) →
    Serving.plane j o v i (Slot.box Slot.util bit) =
      Serving.plane j o u i (Slot.box Slot.util bit)

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

