module

public import Gacs.Paper.Uniform.LiveShiftEntry
public import Gacs.Paper.Uniform.LiveResume

/-! §19.5. Reopen the same line at each work-period boundary. The clock of the next period is all the next period needs. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Scheduled
open Twelve Seventeen Template Access Mail Drainage
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t T n r : ℕ}


namespace Ready
variable (cfg : Ready v d n)

include cfg in
theorem firstRow : Turn.rowAt d.paint (Turn.Powered.controls (d.line v (epoch s.next n))) (epoch s.next n) :=
  cfg.clock (epoch s.next n) le_rfl (by
    have := stages s.next
    change zeroAt s.next n < untilAt s.next n;unfold untilAt;omega)

def nextSeed : Seed s := d.resume v n cfg.firstRow

theorem seedLine (t : ℕ) : cfg.nextSeed.line v t = d.line v (zeroAt s.next n + t) :=
  d.resumeLine v n cfg.firstRow t

theorem seedSite (x i : ℤ) (t : ℕ) : cfg.nextSeed.site v x t i = d.site v x (zeroAt s.next n+t) i :=
  d.resumeSite v n cfg.firstRow x i t

theorem laterClock (good : Colonies v cfg.nextSeed) (lo : zeroAt s.next n ≤ t)
    (hi : t < untilAt s.next (n+1)) : Aligned v d t :=
  (d.afterResume v n cfg.firstRow good lo hi).clock

theorem prepare (good : Colonies v cfg.nextSeed) : Ready v d (n+1) := by
  refine ⟨cfg.fee,cfg.mode,fun t l h => cfg.laterClock good ?_ h⟩
  rw [offsetStep] at l
  omega

end Ready

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Scheduled

