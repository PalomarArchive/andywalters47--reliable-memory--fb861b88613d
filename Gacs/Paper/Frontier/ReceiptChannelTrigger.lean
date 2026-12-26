module

public import Gacs.Paper.Frontier.ReceiptChannelTriggerDate

/-! §§19.4–5. Extract each actual observation time, both locally simultaneous sides, and the unchanged installed read of an arbitrary retained packet. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Live.Mail Live.Mail.Drain ClearLine
open Loading Loading.Post Reserve Reserve.Mouth Caller.Field
namespace Channel
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi cut u v t w : Time}
  {i n pivot : ℕ} {d adj : Bool} {ink : Ribbon.Ink} {p : MapAt}
  (strip : Stretch j o lo hi pivot) (on : i < j.s.Q)
  (cal : Agenda j o lo hi n cut) (supply : Supply a j o lo hi cut n p)
  (watch : Preserve.watched j i)

def AtPitch (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    (j : Stage a.design δ) (o : ℤ) (lo hi cut : Time) (i : ℕ) (p : MapAt) (u : Time) :=
  (∃ t, Post.closingRead j o lo hi i u u t ∧ switch j.h (point j o i) t ∧ t ≤ cut) ∧
    Post.Gate j o lo hi i cut ∧
    ∀ d, ((Post.memory j o i cut).latch.port d).adj = p.tag d i u ∧
    ∀ bit, Post.uses j.s i bit →
      Post.digit j o i cut d bit = p.tape d i u i (Slot.box Slot.util bit)

#print axioms triggered

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

