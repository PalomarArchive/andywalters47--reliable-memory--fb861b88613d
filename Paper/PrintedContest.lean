module

public import Gacs.Paper.S14.PassSize

/-! The comparison of germs as printed on p. 137: the strict ratio 5/4 of (14.5), and a finished far end before size.
The machine of the proof uses another comparison (`Gacs/Paper/S14/Contest.lean`). This one is kept only for the
oscillating row of Section 6. Direction `j` points from the target `a` to the challenger `b`. -/

@[expose] public section

namespace Gacs.Paper.Printed
open Twelve Thirteen Fourteen
noncomputable section

variable {s : Level} (j : Bool) (a b : Sprout s)

def reached := (a.ends j).val = germEnd s j

def larger := 5*a.size.val < 4*b.size.val

def privileged :=
  (¬reached (!j) a ∧ (reached j b ∨ larger a b)) ∨
  (a.dominant = false ∧ b.dominant = true ∧
    ((reached (!j) a ∧ reached j b) ∨
      (¬reached (!j) a ∧ ¬larger b a)))

end
end Gacs.Paper.Printed
