module

public import Gacs.Paper.Frontier.EarlyLocate
public import Gacs.Paper.Frontier.InstalledCore

/-! §§10, 19.5, 20.3 → §21.3. Pass the early initialization test to
the very next level on the same path. Only the control fields decoded
from a fresh initial capture need to be certified by the lower program. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d}

variable (j : Stage p d)

def startCapture (x : ℤ) (t : Time) : Prop :=
  t ≤ j.s.next.high ∧ Fourteen.guard (p.M j.trial (j.n+1)) (decoded j.r j.h) x t true ∧
    found j.r j.h x t

/-- What the start-up proof uses of such a capture: its date, and a guard of its own home from date 0. -/
def startNear (x : ℤ) (t : Time) : Prop :=
  t ≤ j.s.next.high ∧ Twenty.guarded j.r j.h x 0 false

theorem startCapture.near {x : ℤ} {t : Time} (h : j.startCapture x t) : j.startNear x t :=
  ⟨h.1,Twenty.direct j.r j.h (h.2.1 0 zero_le (h.1.trans (by rw [zero_add,two_mul];exact le_self_add)))⟩

def activated :=
  ∀ x t, j.startCapture x t →
    Control.firstRead (p.cell (j.n+1) (content j.r.tracks (block j.s j.L j.h x t))).2

def riseAfter (ok : reliable p.orbit j.trial (j.n+1) j.w) : Stage p d :=
  ⟨j.trial,j.n+1,j.w,j.start,ok⟩

/-- Read the upper control state at its very first occupied switch, with
no assumptions about a still higher level. -/
theorem initialRise (ok : reliable p.orbit j.trial (j.n+1) j.w)
    (hand : handover j.r j.h) (a : j.activated) : (j.riseAfter ok).startBirth := by
  intro x t date gate birth
  have guard : Twenty.guarded j.r j.h x 0 true := gate 0 zero_le
    (date.trans (by rw [zero_add,two_mul];exact le_self_add))
  have safe : protectedReads j.r j.h :=
    fun _ _ => Nineteen.transparent j.r j.h j.gridline j.ground.regular hand
  have hit := earlyFound j.r j.h j.gridline safe (p.wire j.n).standard guard date birth
  change Control.firstRead (p.cell (j.n+1) (decoded j.r j.h x t)).2
  exact (congrArg (fun z : j.U.S => Control.firstRead (p.cell (j.n+1) z).2)
    hit.2.2.2).mpr (a x t ⟨date,gate,hit⟩)

end Stage
end
end Gacs.Paper.Frontier
