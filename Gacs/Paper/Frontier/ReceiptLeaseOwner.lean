module

public import Gacs.Paper.Frontier.ReceiptLeaseWindow

/-! §18.4. A leading home stamp cannot be revived from behind. Once the leading home stamp persists for one full rear observation, the rear must fill. No age budget is necessary. -/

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
local notation "H" => A.M.P.upper
variable {w d : Time} (run : Service A axis takeAt lo hi q)
    (flame : Enabled A axis takeAt lo hi q)
    (cost : Charges A axis takeAt lo hi q)
    (size : 2 ≤ q) (start : lo ≤ w)
    (no : NoStart A axis takeAt w hi q)

include run size start no

theorem headPrior (tag : L t (q-1) = some p) (own : p.home = q-1)
    (old : w+H ≤ u) (le : u ≤ t) (last : t ≤ hi) :
    L u (q-1) = some p := by
  by_contra off
  obtain ⟨v,r,_,rt,paid,call,hit,on⟩ := arose (run.run (q-1) (by omega) (by omega))
    (ack:=fun z => takeAt (q-1) z = some p) (start.trans (le_self_add.trans old)) off le last tag
  have low := (lt_of_add_lt_add_right (old.trans_lt paid)).le
  have act := run.step (q-1) (by omega) (by omega) _ _ (start.trans low) (rt.trans last) call
  rcases act.causes with shift|post|pause
  · rcases shift.source _ on with rear|stay
    · have := (act.old rear).passed
      omega
    exact hit stay.1
  · exact no v r low (rt.trans last) call post.1 ⟨p,on,own⟩
  exact hit (pause.stays.symm.trans on)

include flame

theorem headGone (home : p.home = q-1) (held : ReservedAt A axis takeAt hi q t p)
    (after : w+3*(q.toNat:Time)*H ≤ t) : False := by
  obtain ⟨r,last,obs,hold⟩ := held.call
  have bill : w+H+2*H ≤ t := by
    refine le_trans ?_ after
    calc
      _ = w+3*H := by ring
      _ ≤ w+3*((q.toNat:Time)*H) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (leaseSlack size H) zero_le) _
      _ = _ := by ring
  have last' := obs.before.le.trans last
  obtain ⟨u,v,low,cost,vt,act,same⟩ := latestCall (run.run (q-1-1) (by omega) (by omega))
    ((add_le_add_left (start.trans le_self_add) _).trans bill) last'
  have old := (lt_of_add_lt_add_right (bill.trans_lt cost)).le
  have ahead : L u (q-1-1+1) = some p := by
    rw [sub_add_cancel]
    exact headPrior run size start no held.seen home old (act.before.le.trans vt) last'
  have blank : L v (q-1-1) = none := (congrArg (takeAt (q-1-1)) same.symm).trans hold.rear
  have gate := run.step (q-1-1) (by omega) (by omega) u v low (vt.trans last') act
  cases mark : L u (q-1-1) with
  | none =>
    have lit : lamp q (q-1-1) (L u) := .inr ⟨p,ahead,by omega⟩
    obtain ⟨b,h,_⟩ := (flame _ (by omega) (by omega) _ _ low (vt.trans last') act mark).mpr lit
    rw [blank] at h
    contradiction
  | some x =>
    have e := (gate.old mark).start
    have sub := (gate.old mark).passed
    have noAck : L u (q-1-1+1) ≠ some x := fun m => by
      have := congrArg Token.home (Option.some.inj (ahead.symm.trans m))
      omega
    have result := gate.waitFor mark (by omega) noAck
    rw [blank] at result
    contradiction

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



