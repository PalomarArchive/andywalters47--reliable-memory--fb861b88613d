module

public import Gacs.Paper.Frontier.ShelterKept
public import Gacs.Paper.Frontier.DuetGuard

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

/-- A post-capture strike implies the central band was intact for
the entire active past. The outer band is intact except possibly
in the last 15 dwells. No assumption about the previous task. -/
def PastGoal : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    e.Struck → j.startBirth →
    (∃ t, e.u < t ∧ smudge j.s j.L j.h e.x e.a t) →
    (∀ w, w ≤ e.u → ¬smudge j.s j.L j.h e.x e.a w) ∧
    (∀ y w, w+15*j.s.high ≤ e.u → ¬hitAt j.s j.L j.h e.x e.a true y w)

/-- The home rail seen at any dry launch is the one at entry to
Legalize whenever the first Compute record was dry. -/
def FirstHomeGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    (s : Six.Schedule (completed e).window) {r : Fin 3}
    (z : Record e 0) (p : Record e r), fitsSix e s 0 z → fitsSix e s r p →
    p.home = Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util
      (Serving.snap j e.x z.dates (enter j.s))

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

