module

public import Gacs.Paper.Frontier.ReceiptMarked

/-! §18.1. The active outgoing and return directions both observe the physical front stamp. A free rear slot responds with its own fresh label. These are statements about actual switching calls, not about a hypothetical global tick. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

variable {z : Live.Stamp} (r : Seam a j x y lo hi k)
include r

structure NewPost (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    (j : Stage a.design δ) (x y : ℤ) (k : Bool) (f : Live.Field)
    (w : Time) (z : Live.Stamp) : Prop where
  post : switch j.h x w
  atEnd : (z.target:ℤ) = Live.endAddr j.s k
  initial : box a j (j.h x w) k false f = some z
  previous : ∀ t, t < w → w < t+j.s.high →
    allows k z ((box a j (j.h x t) k false f).map (stamped .touching))
  land : allows k z (box a j (j.h y w) k true f)

variable (quick : Quick j.A x lo hi) (early : lo+j.s.high ≤ w) (space : w+2*j.s.high ≤ hi)
    (new : NewPost a j x y k f w z)

variable (ticket : paidAt a j x k f lo hi)
include quick early space new ticket

variable {b : ℤ} (rear : Column a j b lo hi (Live.endAddr j.s k-dir k))
    (touch : Gap15.near j.A b k = x)
include rear touch

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
