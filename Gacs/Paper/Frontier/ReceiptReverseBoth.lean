module

public import Gacs.Paper.Frontier.ReceiptReverseAgain
public import Gacs.Paper.Frontier.ReceiptReverseEnds

/-! §§16.4 and 18.1 → 19.4. Under two staggered clear strips and the stated edge and stamp conditions, the actual call in either direction offers a fresh stamp from every pitch within 6570Q upper dwells, or a physical observation witnesses the specified adjacent-label conflict. No latch acceptance claimed. -/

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

open Loading
variable {o : ℤ} {pivot home : ℕ} {base start finish a₀ a₁ : Time}
local notation "SourceCells" => indices a j (Post.body j o (!k)) k
local notation "DestCells" => indices a j o k

/-- Past restriction on one physical lane up to one dwell for callbacks already in flight.
The stamps must be well formed, and each label's time at most the later reference age at
its true source. Neither blank registers nor synchronized start dates are stipulated. -/
def historyAt (j : Stage a.design δ) (o : ℤ) (k : Bool) (f : Live.Field) (lo base hi : Time) :=
  seedSafe a j (indices a j (Post.body j o (!k)) k) (indices a j o k) k f lo hi ∧
    ∀ n, n < j.s.Q →
      dated a j (indices a j (Post.body j o (!k)) k) (indices a j o k) k f lo
        (lo+j.s.high) base n

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
