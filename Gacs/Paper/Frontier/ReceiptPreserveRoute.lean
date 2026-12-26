module

public import Gacs.Paper.Frontier.ReceiptPreserveGate

/-! §§18.1–19.5. Restrict listening to the used pitches outside two exposed intervals. The adjacency pin of a visible donor has its own requirement. Closed pitches need no expiry bound. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Loading Loading.Post
namespace Preserve
variable {s : Level} {r : ℕ}
set_option maxRecDepth 2400
open Stage.Pending Reserve.Mouth
variable (goal : Goal) (j : Stage (Assembly.receiver.design goal) goal.val)
    (e : j.Task) {hi cut t : Time} {n i : ℕ} {d h : Bool}
    {base : Fin 2 → ℕ}



def watched {D : Design} {δ : ℝ} (j : Stage D δ) (i : ℕ) :=
  (∃ h, Post.uses j.s i h) ∨ ∃ d, i = controlPitch j d

def Ready (base : Fin 2 → ℕ) :=
  ∀ i h, Post.uses j.s i h → away base i → (Post.memory j e.x i (seedAt j.s e.u)).latch.receiving = true

def Silent (hi cut : Time) (d : Bool) :=
  ∀ i, watched j i →
    hush j e.x (seedAt j.s e.u) hi cut i d

def Donors (hi cut t : Time) (n : ℕ) (d : Bool) :=
  let x := momentInput goal j e t
  (∃ start finish head beginAt anchor ink,
    Span (Ribbon.receiver305 goal) j e.x (seedAt j.s e.u) (!d) n start finish head beginAt anchor cut ink ∧
    Exact (s:=j.s) (Ribbon.receiver305 goal).scale ink ∧
    j.paints (x.side d) (Ribbon.readBand ((Ribbon.receiver305 goal).headerWidth j.n) Slot.util ink) ∧ x.adjacent d = true ∧
    ∀ p, (Post.memory j e.x (controlPitch j p) (seedAt j.s e.u)).latch.receiving = true) ∨
  (Silent goal j e hi cut d ∧ ¬seenLetter j.U.L (x.side d))

variable (b : Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2)) (cal : Agenda j e.x (seedAt j.s e.u) hi n cut)
  (ready : Ready goal j e base)
  (pair : ∀ d, Donors goal j e hi cut t n d)
include b cal pair

end Preserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
