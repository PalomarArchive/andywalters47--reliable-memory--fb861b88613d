module

public import Gacs.Paper.Frontier.ReceiptTransitService

/-! §§18.1, 19.4. At a matching terminal tag the buffer consumed by the guarded read is the previous landing slot, except at address zero in travel order where it is the issuing bank across the seam. -/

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

variable (route : Route a j fromRow intoRow k f lo hi)
include route

variable (on : n < j.s.Q) (low : lo ≤ u) (last : t ≤ hi)
    (call : PhysicalRead j.A (intoRow n) u t)
include on low last call

theorem terminalBank :
    (Live.incoming j.s (X (intoRow n) u) k true f).bank = portIn k f n := by
  cases n with
  | zero =>
    have rim := route.contact (j.s.Q-1) (by omega)
    have seen := sights a j rim.right rim.left (opposite a j rim) low last call
    have edge : facing j.s (X (intoRow 0) u) (!k) = .touching := across (by simpa using seen)
      (seamBehind a j rim call low last)
    unfold Live.incoming
    dsimp only;rw [←facing,edge];rfl
  | succ m =>
    have line := route.receiver
    have seen := sights a j (line.members _ on) (line.members m (by omega))
      (previousSite a j line on) low last call
    have edge : facing j.s (X (intoRow (m+1)) u) (!k) = .same := by
      unfold facing Live.edge
      rw [seen.live,seen.neighbor,seen.sender,seen.there]
      have eq : Live.Mail.place j.s k ((m:ℤ)+1)+dir (!k) = Live.Mail.place j.s k m := by
        rw [Live.Mail.sweep]
        cases k <;> simp [dir]
      simp [eq]
    unfold Live.incoming
    dsimp only;rw [←facing,edge];rfl

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

