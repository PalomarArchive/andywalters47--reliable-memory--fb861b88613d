module

public import Gacs.Paper.Frontier.ReceiptReversePrior

/-! §18.1. A matching stamp just after issue, if absent at an earlier switch, is causally a copy from this address before issue. -/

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
variable {c : Time} (run : Service A axis takeAt lo hi q)
    (inside : 0 ≤ i ∧ i < q)
include run inside

theorem relay (atHome : p.home = i) (low : lo ≤ u) (high : v ≤ hi)
    (read : PhysicalRead A (axis (i+1)) u v)
    (absent : L u (i+1) ≠ some p) (present : L v (i+1) = some p) :
    L u i = some p := by
  have act := run.step (i+1) (by omega) (by omega) u v low high read
  rcases act.causes with step|⟨_,_,b,h,addr⟩|paused
  · simpa using (step.source _ present).resolve_right (fun m => absent m.1)
  · cases Option.some.inj (h.symm.trans present)
    omega
  exact False.elim (absent (paused.stays.symm.trans present))

/-- Include acknowledgements already present at t and those installed shortly afterwards. -/
theorem echo (atHome : p.home = i) (low : lo ≤ c) (armed : switch A.h (axis (i+1)) c)
    (absent : L c (i+1) ≠ some p) (ct : c ≤ t) (tv : t ≤ v)
    (high : v ≤ hi) (soon : v ≤ t+A.M.P.lower/16) (seen : L v (i+1) = some p) :
    ∃ r, c ≤ r ∧ r < t ∧ L r i = some p := by
  have col := run.run (i+1) (by omega) (by omega)
  by_cases had : L t (i+1) = some p
  · obtain ⟨r,z,cz,zt,_,call,off,on⟩ :=
      arose col (ack:=fun x => takeAt (i+1) x = some p) low absent ct (tv.trans high) had
    have cr : c ≤ r := le_of_not_gt fun h => call.stable _ h cz armed
    exact ⟨r,cr,call.before.trans_le zt,
      relay run inside atHome (low.trans cr) (zt.trans (tv.trans high)) call off on⟩
  obtain ⟨r,z,rt,tz,zv,_,call,off,on⟩ :=
    priorSource col (ack:=fun x => takeAt (i+1) x = some p)
      (low.trans ct) had tv high soon seen
  have cr : c ≤ r := le_of_not_gt fun h => call.stable _ h (ct.trans_lt tz) armed
  exact ⟨r,cr,rt,relay run inside atHome (low.trans cr) (zv.trans high) call off on⟩

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


