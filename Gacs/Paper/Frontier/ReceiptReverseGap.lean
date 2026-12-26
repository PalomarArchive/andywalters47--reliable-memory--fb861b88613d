module

public import Gacs.Paper.Frontier.ReceiptReversePrior

/-! §18.1. When the backward trigger finds an empty sender, exclude every causal source at that sender that could still create an immediate stale acknowledgement. -/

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

variable (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower)
    (began : Seven.nextSwitch A.h (axis i) b d) (bound : d ≤ b+A.M.P.upper)
    (next : Seven.nextSwitch A.h (axis i) d t) (ending : t ≤ hi)
    (empty : lane A axis takeAt d i = none)
include run inside first lit ratio began bound next ending empty

/-- If the near switch at d leaves a blank, its own site was not showing its home stamp
after the first lower dwell of the forward exposure. Otherwise removal would require an
acknowledgement within the protected interval, even allowing unequal clock phases. -/
theorem noPending (atHome : p.home = i)
    (late : b+A.M.P.lower ≤ r) (seen : r < t) : L r i ≠ some p := by
  have member := run.run i inside.1 (by omega)
  have dx := next.1.le.trans ending
  intro old
  have gap : A.M.P.upper < 2*A.M.P.lower :=
    le_self_add.trans_lt (earlyEnough A ratio)
  rcases lt_or_ge r d with earlier|after
  · obtain ⟨s,proof⟩ := member.read_switch ((le_self_add.trans first).trans_lt began.1)
      dx began.2.1
    have low := (lt_of_add_lt_add_right ((first.trans_lt began.1).trans proof.short)).le
    have short : d ≤ r+A.M.P.lower := by
      refine bound.trans (le_trans (add_le_add_right gap.le _) ?_)
      rw [two_mul,←add_assoc]
      gcongr
    have same : L s i = some p := (congrArg (takeAt i)
      (shortBefore member began.2.1 dx proof
        ((le_self_add.trans first).trans (le_self_add.trans late)) short earlier).symm).trans old
    have prev : b ≤ s+A.M.P.lower := by
      suffices h : b+A.M.P.lower ≤ s+A.M.P.lower+A.M.P.lower from le_of_add_le_add_right h
      rw [add_assoc,←two_mul]
      exact late.trans ((earlier.trans proof.short).le.trans (add_le_add_right gap.le _))
    have soon := proof.before.trans_le bound
    have absent := unbacked run inside first lit atHome low (proof.before.le.trans dx)
      prev (soon.trans_le (add_le_add_right gap.le _))
    have written := (run.step _ inside.1 (by omega) _ _ low dx proof).waitFor same
      (by omega) absent
    rw [empty] at written;contradiction
  have stable : L r i = L d i :=
    congrArg (takeAt i) (throughout member.ground.regular.right next after seen)
  rw [stable,empty] at old;contradiction

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

