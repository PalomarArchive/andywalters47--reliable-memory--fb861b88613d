module

public import Gacs.Paper.Frontier.ReceiptReverseSweep

/-! §18.1. Any acknowledgement of the maximum sender address at the first landing slot comes from an actual copy of that stamp at the leading edge in the preceding five upper dwells. -/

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
variable (run : Service A axis takeAt lo hi q) (size : 2 ≤ q) (front : p.home = q-1)
include run size front

set_option maxHeartbeats 440000 in
theorem oldFirst (late : lo+5*A.M.P.upper ≤ t) (last : t ≤ hi)
    (seen : L t q = some p) :
    ∃ u, lo ≤ u ∧ u < t ∧ t < u+5*A.M.P.upper ∧ L u (q-1) = some p := by
  have sum (w : Time) : w+5*A.M.P.upper = w+A.M.P.upper+2*A.M.P.upper+2*A.M.P.upper := by ring
  have bound : lo+A.M.P.upper+2*A.M.P.upper+2*A.M.P.upper ≤ t := (sum lo).symm.le.trans late
  have first : lo+2*A.M.P.upper ≤ t :=
    (add_le_add_left (le_self_add.trans le_self_add :
      lo ≤ lo+A.M.P.upper+2*A.M.P.upper) (2*A.M.P.upper)).trans bound
  obtain ⟨u,low,ut,date,old⟩ := serviceAt run (i:=q) (by omega) first last
  have long : t < u+5*A.M.P.upper := by
    rw [sum]; exact date.trans_le (add_le_add_left (le_self_add.trans le_self_add) _)
  rcases old.ordinary (by omega) with move|⟨_,bad,_⟩
  case inr => omega
  rcases move.source p seen with prev|⟨held,⟨_,above⟩|⟨endAt,_⟩⟩
  · exact ⟨u,low,ut,long,prev⟩
  case inr.inr => omega
  have paid := (lt_of_add_lt_add_right (bound.trans_lt date)).le
  obtain ⟨v,_,before,cost,prior⟩ := serviceAt run (i:=q+1) (by omega)
    ((add_le_add_left le_self_add _).trans paid) (ut.le.trans last)
  have early := (lt_of_add_lt_add_right (paid.trans_lt cost)).le
  have gone : L v q ≠ some p := by
    intro atV
    obtain ⟨m,got,equal|later⟩ := prior.passing (p:=p) (by simpa using atV) (by omega)
    · exact above (equal ▸ got)
    have := (old.old got).stop
    omega
  obtain ⟨d,r,_,rt,recent,call,off,on⟩ := arose (run.run q (by omega) (by omega))
    (ack:=fun z => takeAt q z = some p) (le_self_add.trans early) gone before.le
    (ut.le.trans last) held
  have floor := (lt_of_add_lt_add_right (early.trans_lt recent)).le
  have source := run.step q (by omega) (by omega) d r floor (rt.trans (ut.le.trans last)) call
  refine ⟨d,floor,(call.before.trans_le rt).trans ut,?_,?_⟩
  · rw [sum]
    exact date.trans (add_lt_add_left (cost.trans (add_lt_add_left recent _)) _)
  rcases source.ordinary (by omega) with step|⟨_,bad,_⟩
  · exact (step.source _ on).resolve_right (fun h => off h.1)
  omega

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

