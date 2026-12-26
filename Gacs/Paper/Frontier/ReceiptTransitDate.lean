module

public import Gacs.Paper.Frontier.ReceiptTransitBarrier

/-! §18.1. A new stamp initially absent ahead must reach its exact receiving pitch within 17Q upper dwells. No fixed switch periods, common phases, blank channel, suppression of other posts, or assumptions on the reader of a later latch. -/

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
include run

variable (launched : Launch A axis takeAt w p) (since : lo ≤ w)
include launched since

local notation "warm" => fillTime q w A.M.P.upper

theorem arrives (room : w+17*(q.toNat:Time)*A.M.P.upper ≤ hi) :
    ∃ t ∈ Set.Icc w (w+17*(q.toNat:Time)*A.M.P.upper), L t (q+p.home) = some p := by
  let deadline := w+17*(q.toNat:Time)*A.M.P.upper
  have earlier : w ≤ deadline := le_self_add
  have e := run.legal w ⟨since,earlier.trans room⟩ launched.tag
  have width := e.stop
  have home := e.start
  have equation : deadline = warm+((3*q).toNat:Time)*(5*A.M.P.upper) := by
    unfold deadline fillTime
    rw [show (3*q).toNat = 3*q.toNat by omega,Nat.cast_mul,Nat.cast_ofNat];ring
  by_contra! no
  have missing : Missing A axis takeAt w deadline p (q+p.home) := by
    intro t h i after found
    have other := (run.legal t ⟨since.trans h.1,h.2.trans room⟩ found).coming
    have eq := le_antisymm other after
    exact no t h (eq ▸ found)
  have time : warm ≤ deadline := le_self_add.trans equation.ge
  have pressureAt : w+(wind (q+p.home) p:Time)*(2*A.M.P.upper) ≤ deadline := by
    rw [show wind (q+p.home) p = q.toNat by unfold wind;omega];exact time
  obtain ⟨a,seen,newer⟩ := pressure run launched since (by omega) le_rfl missing pressureAt room
  have rank : distance q (q+p.home) a ≤ (3*q).toNat := by
    unfold distance; omega
  have ends := endOfWait run launched since newer
    (show pending A axis takeAt w deadline p (q+p.home) q by simpa [pending] using missing)
    seen room (by apply le_trans _ equation.ge;gcongr)
  omega
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

