module

public import Gacs.Paper.Frontier.ReceiptSpoolLamp

/-! §18.4. Read the occupied leading sender through the actual two-Q expiration guard and the terminal receiver exception. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Spool
open Mark
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ)
  {src dst : ℕ → ℤ} {k l : Bool} {f : Live.Field} {lo hi u t : Time} {n : ℕ} {i : ℤ} {r : ℤ → Mark}
local notation "Cells" => ClearLine.physical j.s src dst
local notation "J" => journal a j src dst k f
local notation "X" => sight a j

variable (route : Route a j src dst k f lo hi)
  (seed : seedSafe a j src dst k f lo hi)
  (price : LeadPrice a j src dst k f lo hi)


theorem stays {s : Level} {c : Ten.Input Card} {x : Lane} {p : Token} {z : ℤ}
    (view : Motion s k false c f z i x)
    (member : c.center.here.member = true) (endAt : i+1 = s.Q)
    (seen : x i = some p) (tail : p.home ≠ 0)
    (rear : x (i-1) = none) (ack : x (i+1) = some p)
    (young : c.center.here.age < s.growing)
    (lower : c.center.here.age ≤ p.time+2*s.Q)
    (upper : p.time ≤ c.center.here.age+2*s.Q) :
    Live.sent s .guarded c k false f = some (Drain.packet s k false p) := by
  have head : c.center.here.addr = Live.endAddr s k := by
    have edge : i=z := view.slot
    exact view.position.trans ((Live.Mail.leading s k z).mpr (by omega))
  have present : c.center.mail k false f = some (Drain.packet s k false p) :=
    view.center.trans (by rw [seen];rfl)
  have old : ((Drain.packet s k false p).target:ℤ) ≠ Live.endAddr s (!k) := by
    rw [Drain.packet,Live.Mail.target _ _ _ (legalHome view.scope seen)]
    exact mt (Live.Mail.trailing _ _ _).mp tail
  have hole : (Live.incoming s c k false f).letter = none :=
    view.inbound.trans (by rw [rear];rfl)
  have called := (nextTag view seen).trans (decide_eq_true ack)
  have held := Reserved.held s c k f _ member young head present old hole called lower upper
  rw [Live.sent,held]
  exact present

include route seed price
end Spool

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
