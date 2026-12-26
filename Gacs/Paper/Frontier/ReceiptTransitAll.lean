module

public import Gacs.Paper.Frontier.ReceiptTransitReceipt

/-! §§18.1, 19.4. All addresses of the directed channel for one field reach the receiver in 19Q upper dwells, or a real read in that window meets the explicit adjacent-label conflict. This concerns the offers at their own dates, not simultaneous latch acceptance. -/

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

local notation "Cells" => physical j.s fromRow intoRow
local notation "J" => journal a j fromRow intoRow k f
local notation "X" => sight a j

theorem during {a₀ b₀ : Time}
    (e : encounter a j fromRow intoRow k f a₀ b₀) (early : lo ≤ a₀) (late : b₀ ≤ hi) :
    encounter a j fromRow intoRow k f lo hi := by
  obtain ⟨i,u,t,h,b,c,on,u₁,t₁,real,bound,old,new,conflict⟩ := e
  exact ⟨i,u,t,h,b,c,on,early.trans u₁,t₁.trans late,real,bound,old,new,conflict⟩

def forwardBy (s : Level) (seed : Time) := seed+19*(s.Q:Time)*s.high

variable {seed : Time} (act : Active a j fromRow k f lo seed hi)
    (row : ReadyRow a j intoRow k f lo seed hi) (run : Route a j fromRow intoRow k f lo hi)
include act row run

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

