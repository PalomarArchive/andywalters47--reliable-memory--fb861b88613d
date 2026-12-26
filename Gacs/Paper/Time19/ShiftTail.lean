module

public import Gacs.Paper.Control.Put

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase.Shift
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control
open scoped Classical
noncomputable section
variable {s : Level}

theorem putEnds (x : D s) (r : Decision) : (put x r).ends = x.ends := by
  unfold put; split <;> rfl
