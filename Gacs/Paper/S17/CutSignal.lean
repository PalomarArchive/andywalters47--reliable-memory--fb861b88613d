module

public import Gacs.Paper.S17.GermCut
public import Gacs.Paper.S17Control

/-! 16.4 → vertical price. Recover the whole freeze timer and its signed pin from the same coupled step. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Control
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}

/-- The pending program write does not touch the actual thaw timer. -/
theorem put_thaw (d : Control.D s) (x : Decision) :
    (Control.put d x).thawWait = d.thawWait := by
  unfold Control.put
  split <;> rfl

/-- The pulse stored at an occupied output, including the
timer paying for a stale mark. -/
def stored (z : Control.D s) : Frost :=
  ⟨z.repair.frozen,z.raise,z.thawWait⟩

/-- The coupled step writes exactly the pin, sign and pending timer
of the exposed-pulse rule, even at a last-age or retiring member. -/
theorem full_pulse (r : Follows i z) (h : i.center.2.kind = .member) :
    stored z = propped (lackSide i) (exposedPulse (pulseRead i) i.center.2.thawWait) := by
  obtain ⟨x,rfl⟩ := r.on (r.remains (by rw [h]; trivial))
  rw [stored,put_repair,put_raise,put_thaw,←pinWrite_eq]
  change Frost.mk (writeCore i _).val.frozen
    (if i.center.2.kind = .member then (freezeStep i).rise else _)
    (if i.center.2.kind = .member then (freezeStep i).keep else loaded _) = _
  simp only [writeCore,h,ite_true,freezeStep]

end
end Gacs.Paper.Seventeen
