module

public import Gacs.Paper.Frontier.ReceiptTransitLarger

/-! §18.1. Every visit to a mobile blocker in the undelivered suffix strictly reduces the remaining address rank. A step toward the sender extends the suffix because the higher blocker itself rules out a held copy there. -/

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

variable {m : Token}
local notation "warm" => fillTime q w A.M.P.upper

set_option maxHeartbeats 470000 in
theorem endOfWait {i : ℤ} {t : Time} {a : Token} (priorTag : p.home < a.home)
    (absent : pending A axis takeAt w t p i q) (seen : L t i = some a) (last : t ≤ hi)
    (budget : warm+(distance q i a:Time)*(5*A.M.P.upper) ≤ t) :
    i = q+a.home := by
  have first : lo ≤ warm := since.trans le_self_add
  have info := run.legal t ⟨first.trans (le_self_add.trans budget),last⟩ seen
  by_contra e
  have m := lt_of_le_of_ne info.coming e
  have pos : 1 ≤ distance q i a := by
    have := info.range
    have := info.stop
    unfold distance;omega
  have long : warm+5*A.M.P.upper ≤ t := by
    simpa using (show warm+((1:ℕ):Time)*(5*A.M.P.upper) ≤ t by
      refine le_trans ?_ budget
      gcongr)
  obtain ⟨u,l,r,price,old⟩ := traceLarger run launched since long last priorTag absent seen m
  have ut := r.le.trans last

  rcases old with prev | ⟨c,next,order⟩
  · have prev' := extendBack run launched since
      (Missing.part absent (n:=min i (q+p.home)) le_rfl r.le)
      (le_self_add.trans l) ut (fun h => by
        have eq : a = p := Option.some.inj (prev.symm.trans h)
        exact priorTag.ne (congrArg Token.home eq.symm))
    have less : distance q (i-1) a < distance q i a := by
      unfold distance at *;omega
    have endAt := endOfWait priorTag prev' prev ut (speed less budget price)
    omega
  have beyond : pending A axis takeAt w u p (i+1) q :=
    Missing.part absent (by omega) r.le
  have less : distance q (i+1) c < distance q i a := by
    unfold distance at *;omega
  have endAt := endOfWait (priorTag.trans order) beyond next ut (speed less budget price)
  omega
termination_by distance q i a

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

