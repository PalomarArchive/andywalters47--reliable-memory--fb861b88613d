module

public import Gacs.Paper.Uniform.LiveLocalQuiet

/-! §18.5 → §19.11. Characterize the two fields of an old
order on any destination untouched by a leg. This is true
even on an invalid address or a repeated physical read. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve
open scoped Classical
noncomputable section

namespace Proc


def action (o : Orders) (j : ℕ) := (o.move j,o.action j)

def avoids (l : Option Leg) (j : ℕ) :=
  ∀ a, l = some a → j ≠ a.route.inner ∧ j ≠ a.route.inner+1 ∧ a.route.dst.place ≠ .bank j

theorem courier (o : Orders) (s : Level) (b : Ten.Input View) (leg : Option Leg)
    (advance : Bool) {j : ℕ} (safe : avoids leg j) :
    action (carrying s b leg o advance).2 j = action o j :=
  Quiet.stays o s b leg advance j safe

end Proc
end
end Gacs.Paper.Uniform.Live.Systematic
