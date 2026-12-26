module

public import Gacs.Paper.Frontier.ReceiptWaveFront

/-! §18.1. A front response opens the next column toward the rear within two more upper dwells. The condition on the deadline is physical time only, and no later slot value is assumed. -/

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

open Live.Mail
variable {loc : ℕ → ℤ} {i n : ℕ} {seed : Time}

structure Active (loc : ℕ → ℤ) (k : Bool) (f : Live.Field) (lo seed hi : Time) : Prop
    extends Quiet a j loc k f lo seed hi where
  quick : ∀ i, i < j.s.Q → Quick j.A (loc i) lo hi
  run : ∀ i, i < j.s.Q → ∀ t ∈ Set.Ioc seed hi, ageAt j (loc i) t < j.s.growing
  forward : ∀ i, i+1 = j.s.Q → ∃ y, Seam a j (loc i) y lo hi k ∧
    box a j (j.h y seed) k true f = none

variable (act : Active a j loc k f lo seed hi)
include act

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


