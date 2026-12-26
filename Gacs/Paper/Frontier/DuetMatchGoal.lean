module

public import Gacs.Paper.Frontier.DuetOldWord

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

open MailTime MailTime.Preserve

/-- The actual capture need only agree off the same symbol mask
with some encoded word. Its interpretation is unconstrained. -/
def conforms {s : Level} {r : ℕ} (ok : Scale s.plan r)
    (scar : Fin 2 → ℕ) (x : Ribbon.Ink) :=
  ∃ bits, ∀ p : Fin (checks s + 8), Twenty.outside scar p.val →
    Ribbon.wordAt (checks s) (degree s r) Slot.util x p =
    (RS.binaryCode (n:=checks s) (t:=4) (degree s r) (header_room s ok)).encode bits p

def ReadingGoal : Prop :=
  ∀ {s : Level} {r : ℕ} (ok : Scale s.plan r) (room : Ribbon.Room s r)
    {x y : Ribbon.Ink} {scar : Fin 2 → ℕ}, conforms ok scar y →
    (∀ p : Fin (checks s + 8), Twenty.outside scar p.val →
      Ribbon.wordAt (checks s) (degree s r) Slot.util x p =
      Ribbon.wordAt (checks s) (degree s r) Slot.util y p) →
    Ribbon.readBand room Slot.util x = Ribbon.readBand room Slot.util y

/-- Read a previous period as a code producer only, with no prior
Task, clean guard reaching into the future or truth of its input. -/
def PriorProcess : Prop :=
  ∀ {g : Goal} (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)
    {a b : Time} {m : ℕ},
    let A := Ribbon.receiver305 g
    j.startBirth → Caller.Field.Survey A j e.x a b m → ¬Caller.Field.wipe A j e.x a b →
    Caller.Clip j e.x a b e.u m →
    Exact (s:=j.s) A.scale (scanAt A j e.x e.u)

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

