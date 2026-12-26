module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Frontier.ReceiptChannelOriginView

/-! §§18.1–19.4. Apply the actual send to both utility coordinates on members and on a live nonmember with a signed address. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Channel
set_option maxRecDepth 3200
open Reserve.Bus Loading.Post Live.Desk

private theorem pitch {r : Line} {s : Level} {i : ℤ} (on : r.inside s i)
    (yes : r.role s i) : Mail.within s (r.loc s i) := by
  rcases yes with a|b
  · exact (rearPlace on (.inl a) (firstHalf r s a)).1
  rw [spot,lastHalf r s b,ite_eq_left rfl]
  have := on.2
  unfold Mail.within
  unfold Line.q at *
  omega

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p b : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s
local notation "Bank" => Caller.bank a.frame j.n

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
