module

public import Gacs.Paper.Frontier.ShelterFeed
public import Gacs.Paper.Frontier.ReceiptRestartWord
public import Gacs.Paper.Frontier.ReceiptPreserveToken

/-! §19.5. The physical condition for the home input is preservation
of the addressed utility pitches, either exactly or up to two
exceptional intervals if the original word was encoded. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}



open Caller.Field Live.Parity.Height Live.Recover




open MailTime MailTime.Preserve

def Record.holdsDigit (p : Record e r) (i : ℕ) (lane : Bool) :=
  let cut := p.dates i (jobBegin j.s r 1)
  (Post.memory j e.x i cut).narrow (Slot.box Slot.util lane) =
    (Post.memory j e.x i e.u).narrow (Slot.box Slot.util lane)

def Record.undisturbed (p : Record e r) : Prop :=
  ∀ i lane, Post.uses j.s i lane → p.holdsDigit i lane

def Record.saved (p : Record e r) : Prop :=
  ∃ base : Fin 2 → ℕ, ∀ i lane, Post.uses j.s i lane → away base i → p.holdsDigit i lane

def KeptGoal : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)
    (e : j.Task), j.startBirth → ∀ (r : Fin 3) (p : Record e r),
    p.undisturbed ∨
      (p.saved ∧ (Floor.renewed g j e.x e.u ∨ Post.native (Ribbon.receiver305 g) j e.x e.u)) →
    p.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.x e.u)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
