module

public import Gacs.Paper.Frontier.ReceiptReversePick

/-! §18.1. The front sender must really post again after any chosen date within 2530Q+1 upper dwells. The observation can precede the date by less than one upper dwell. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ}

local notation "L" => lane A axis takeAt
variable {w : Time} (run : Service A axis takeAt lo hi q)
    (flame : Enabled A axis takeAt lo hi q)
include run flame

set_option maxHeartbeats 600000 in
theorem firstLine (cost : Charges A axis takeAt lo hi q)
    (size : 2 ≤ q) (boundary : lo+A.M.P.upper ≤ w)
    (room : w+2530*(q.toNat:Time)*A.M.P.upper+A.M.P.upper ≤ hi) :
    ∃ u t, lo ≤ u ∧ w < u+A.M.P.upper ∧ w < t ∧
      t ≤ w+2530*(q.toNat:Time)*A.M.P.upper+A.M.P.upper ∧
      PhysicalRead A (axis (q-1)) u t ∧ L u (q-1) = none ∧ Own (L t (q-1)) (q-1) :=
  fastOpening run flame cost size boundary room

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



