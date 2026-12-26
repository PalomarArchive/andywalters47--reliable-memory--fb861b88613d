module

public import Gacs.Paper.Frontier.ReceiptTransitSeed
public import Gacs.Paper.Frontier.ReceiptDrainIssue

/-! §§18.1, 19.4. From any first real post in a precleared activation to an addressed read of the same token within 17QH, except for a witnessed local ordering obstruction. Other senders and other activations may run throughout. -/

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

open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {fromRow intoRow : ℕ → ℤ} {i : ℤ} {n : ℕ}

def FreshOffer (fromRow intoRow : ℕ → ℤ) (k : Bool) (f : Live.Field)
    (n : ℕ) (lo w hi : Time) :=
  ∃ d u t, d ∈ Set.Ico lo w ∧ PhysicalRead j.A (fromRow n) d w ∧
    w < u ∧ t ≤ hi ∧ PhysicalRead j.A (intoRow n) u t ∧
    (let p := Live.issued (sight a j (fromRow n) d).center.here f
     sentAt a j fromRow k f n w = some p ∧
      Live.addressed j.s .guarded (sight a j (intoRow n) u) k f =
        some (stamped .touching p,some (!k),portIn k f n))

local notation "Cells" => physical j.s fromRow intoRow
local notation "J" => journal a j fromRow intoRow k f
local notation "X" => sight a j

variable {seed : Time}
    (q : Quiet a j fromRow k f lo seed hi)
    (r : ReadyRow a j intoRow k f lo seed hi)
include q r

variable (run : Route a j fromRow intoRow k f lo hi)
include run

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

