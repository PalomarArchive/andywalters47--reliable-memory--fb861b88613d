module

public import Gacs.Paper.Frontier.ReceiptReverseBasis

/-! §18.1. A forward sender showing its own marker for two lower dwells gives a longer interval in which an acknowledgement of its predecessor is impossible. Derive the prehistory from the actual motion rule. -/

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
variable {b d c a r w : Time} (run : Service A axis takeAt lo hi q)
    (inside : 0 ≤ i ∧ i+1 < q) (first : lo+A.M.P.upper ≤ b)
    (lit : Signal A axis takeAt hi (i+1) b)

include lit in
theorem Signal.other (atHome : p.home = i) (on : b ≤ u) (final : u ≤ hi)
    (short : u < b+2*A.M.P.lower) : L u (i+1) ≠ some p := by
  obtain ⟨a,old,addr⟩ := lit.owned u on final short
  intro eq
  cases Option.some.inj (old.symm.trans eq)
  omega

include run inside first lit

/-- A call that starts a home stamp at the forward sender cannot have read its predecessor's stamp.
The entire preceding lower dwell therefore lacks that possible acknowledgement. -/
theorem unbacked (atHome : p.home = i) (early : lo ≤ u) (final : u ≤ hi)
    (prior : b ≤ u+A.M.P.lower) (short : u < b+2*A.M.P.lower) :
    L u (i+1) ≠ some p := by
  rcases le_or_gt b u with e|e
  · exact Signal.other lit atHome e final short
  have m := run.run (i+1) (by omega) (by omega)
  obtain ⟨v,call⟩ := m.read_switch (early.trans_lt e) lit.live lit.begins
  have low := (lt_of_add_lt_add_right (first.trans_lt call.short)).le
  obtain ⟨a,h,loc⟩ := lit.owned b le_rfl lit.live (lt_add_of_pos_right _ (by
    have := A.M.P.pos;positivity))
  have read := run.step (i+1) (by omega) (by omega) _ _ low lit.live call
  intro eq
  have old : L v (i+1) = some p := (congrArg (takeAt (i+1))
    (shortBefore m lit.begins lit.live call early prior e).symm).trans eq
  rcases read.causes with step|⟨off,_⟩|paused
  · rcases step.source _ h with prev|⟨held,_⟩
    · have := (read.old prev).passed
      omega
    cases Option.some.inj (held.symm.trans old)
    omega
  · rw [old] at off;contradiction
  cases Option.some.inj ((paused.stays.symm.trans h).symm.trans old)
  omega

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


