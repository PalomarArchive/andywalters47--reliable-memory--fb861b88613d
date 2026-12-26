module

public import Gacs.Paper.Frontier.ReceiptTransitBlock

/-! §18.1. Apply the causal cost bound to any mobile higher-address blocker in an unvisited suffix. A fresh post on the rest of the lane or an earlier wave behind this one is unrestricted. -/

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

set_option maxHeartbeats 510000 in
theorem traceLarger (late : warm+5*A.M.P.upper ≤ t) (last : t ≤ hi)
    (priorTag : p.home < m.home) (absent : pending A axis takeAt w t p i q)
    (seen : L t i = some m) (mobile : i < q+m.home) :
    ∃ u, warm ≤ u ∧ u < t ∧ t < u+5*A.M.P.upper ∧
      (L u (i-1) = some m ∨ ∃ b, L u (i+1) = some b ∧ m.home < b.home) := by
  have sum (w : Time) : w+5*A.M.P.upper = w+A.M.P.upper+2*A.M.P.upper+2*A.M.P.upper := by ring
  have bound : warm+A.M.P.upper+2*A.M.P.upper+2*A.M.P.upper ≤ t := (sum warm).symm.le.trans late
  have first : warm+2*A.M.P.upper ≤ t := (add_le_add_left (le_self_add.trans le_self_add : warm ≤ warm+A.M.P.upper+2*A.M.P.upper) (2*A.M.P.upper)).trans bound
  have lower : lo ≤ warm := since.trans le_self_add
  have info := run.legal t ⟨lower.trans (le_self_add.trans late),last⟩ seen
  have within := priorTag.trans_le info.passed
  obtain ⟨u,_,ut,date,real⟩ := serviceAt run info.range
    ((add_le_add_left lower _).trans first) last
  have paid := (lt_of_add_lt_add_right (bound.trans_lt date)).le
  have low := (le_self_add.trans le_self_add).trans paid
  have old := blocked run launched since within (Missing.part absent le_rfl ut.le) low (ut.le.trans last) real
  have long : t < u+5*A.M.P.upper := by
    rw [sum]; exact date.trans_le (add_le_add_left (le_self_add.trans le_self_add) _)
  rcases old.source m seen with prev|⟨held,⟨_,above⟩|⟨endAt,_⟩⟩
  · exact ⟨u,low,ut,long,.inl prev⟩
  · by_cases next : ∃ b, L u (i+1) = some b ∧ m.home < b.home
    · exact ⟨u,low,ut,long,.inr next⟩
    ·
      have room := info.range
      have width := info.stop
      obtain ⟨v,_,before,cost,prior⟩ := serviceAt run (i:=i+1) (by omega)
        ((add_le_add_left (lower.trans le_self_add) _).trans paid) (ut.le.trans last)
      have early := (lt_of_add_lt_add_right (paid.trans_lt cost)).le
      have gone : L v i ≠ some m := by
        intro atV
        obtain ⟨r,out,same|more⟩ :=
          prior.passing (p:=m) (by simpa only [add_sub_cancel_right] using atV) mobile
        · exact above (same ▸ out)
        exact next ⟨r,out,more⟩
      obtain ⟨d,floor,due,recent,hit⟩ :=
        blockerSource run launched since within info.range (Missing.part absent le_rfl ut.le)
          held early before.le (ut.le.trans last) gone
      refine ⟨d,floor,due.trans ut,?_,.inl hit⟩
      rw [sum]
      exact date.trans (add_lt_add_left (cost.trans (add_lt_add_left recent _)) _)
  · exact False.elim (mobile.ne endAt)

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

