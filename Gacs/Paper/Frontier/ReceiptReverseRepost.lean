module

public import Gacs.Paper.Frontier.ReceiptReverseRise

/-! §18.1. On an active route with ordered observations, one strict increment of the front age after a warm-up forces every sender to post, with a real issue observation strictly after the chosen starting time. -/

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

def sweepBy (q : ℤ) (d H : Time) := fillTime q (renewedBy q d H) H
local notation "L" => lane A axis takeAt
variable {w d : Time} {clock : ℤ → Time → ℕ} (run : Service A axis takeAt lo hi q)
    (flame : Enabled A axis takeAt lo hi q)
    (cost : Charges A axis takeAt lo hi q) (stamp : Stamps A axis takeAt lo hi q clock)
    (size : 2 ≤ q) (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower)
    (prompt : ∀ i, 0 ≤ i → i < q → Quick A (axis i) lo hi)
include run flame cost stamp size ratio prompt

local notation "H" => A.M.P.upper


theorem reposted (start : lo ≤ w) (slack : sameThrough q w H ≤ d)
    (raised : clock (q-1) (sameThrough q w H) < clock (q-1) d)
    (budget : sweepBy q d H ≤ hi) (on : 0 ≤ i ∧ i < q) :
    ∃ u v p, w < u ∧ v ≤ sweepBy q d H ∧ Birth A axis takeAt i p u v ∧ p.time = clock i u := by
  have edge : w+H+20*(q.toNat:Time)*H ≤ sameThrough q w H := le_self_add
  obtain ⟨b,bb,lit⟩ := fromRise run flame cost stamp size (prompt _ (by omega) (by omega)) start
    slack raised (le_self_add.trans budget)
  have paid : lo+H ≤ b := (add_le_add_left start H).trans
    ((le_self_add.trans edge).trans bb.1.le)
  have limit : fillTime q b H ≤ sweepBy q d H := add_le_add_left bb.2 _
  obtain ⟨t,l,pulse⟩ := sweepBack run flame ratio prompt paid lit (limit.trans budget) on
  obtain ⟨p,tag,home⟩ := pulse.owned _ le_rfl pulse.live
    (lt_add_of_pos_right _ (by have := A.M.P.pos;positivity))
  have enough := edge.trans (bb.1.le.trans (l.1.trans pulse.live))
  obtain ⟨e,ee,empty⟩ := unmarked run flame size on (start.trans le_self_add) enough
  obtain ⟨u,v,low,early,whenAt,birth,_⟩ := bornAfter run on home
    ((add_le_add_left start _).trans ee.1) (ee.2.trans (edge.trans (bb.1.le.trans l.1)))
    pulse.live (fun old => empty p old home) tag
  exact ⟨u,v,p,lt_of_add_lt_add_right (ee.1.trans_lt early),whenAt.2.trans (l.2.trans limit),
    birth,stamp.written _ on.1 on.2 _ _ low (whenAt.2.trans pulse.live)
      birth.began birth.vacant p birth.mark home⟩

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


