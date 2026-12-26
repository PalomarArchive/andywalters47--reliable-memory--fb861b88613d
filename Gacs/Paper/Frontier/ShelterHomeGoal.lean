module

public import Gacs.Paper.Frontier.ShelterFeed
public import Gacs.Paper.Frontier.WorkRecovery
public import Gacs.Paper.Frontier.WorkBandAllJobs

/-! §19.6 → resetIsland and the next §20 randomization. A single claim
about the central decoder on a paid, guarded, second or third read.
The actual dates belong to lower calls. No correctness of a vote,
random bit or executable setup is assumed separately. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
open Caller.Field Live.Parity.Height Live.Recover

def ProtectedHome : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task), e.Struck →
    j.startBirth → ∀ r : Fin 3, 0 < r.val →
    ∀ lo hi pivot low high (dates : ℕ → ℕ → Time),
      e.u ≤ lo → hi ≤ e.v →
      (∀ w, smudge j.s j.L j.h e.x e.a w → w ≤ hi+3*j.s.high →
        w+60000000*j.s.high < lo) →
      Serving.Deck j e.x lo hi pivot low →
      Serving.Bounded j e.x lo hi dates low high →
      low ≤ jobBegin j.s r 1 → resetAge j.s r ≤ high →
      Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util
        (Serving.snap j e.x dates (jobBegin j.s r 1)) = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.x e.u)

def ProtectedStart : Prop :=
  ProtectedHome → ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task),
    e.Struck → ∀ (init : j.startBirth) (run : GTargets.actual),
    let w := select e run init (canonical e run init)
    (watch Assembly.receiver g e (report g e w)).starts

def ProtectedFull : Prop :=
  ProtectedHome → ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task),
    e.Struck → j.startBirth → ∀ lo hi pivot, e.u ≤ lo → hi ≤ e.v →
      (∀ w, smudge j.s j.L j.h e.x e.a w → w ≤ hi+3*j.s.high →
        w+60000000*j.s.high < lo) → Stretch j e.x lo hi pivot →
      (bareMachine (Ribbon.receiver305 g) j e.x lo hi).center =
        Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.x e.u)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
