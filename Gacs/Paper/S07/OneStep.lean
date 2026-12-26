module

public import Gacs.Paper.S07.Past

/-! §7.1 for the wide noise class. A fresh row is now the row of letters
itself. Its law is not fixed. Only the worst case is bounded, in `Upper`. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory
open Gacs.Strong (Word Path)

variable {q : ℕ}

abbrev Paths (q : ℕ) := Path ℤ q
abbrev Draw (q : ℕ) := ℤ → Word q

end Gacs.Paper.Seven
