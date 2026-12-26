module

public import Gacs.Paper.Uniform.LiveReaderVacant

/-! §19.5. The literal correction terminals are the sixteen real register operations. The last gate writes the decoded destination chosen by the scheduled command. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Parity.Syntax (fillBit)
set_option synthInstance.maxSize 1024
variable {F C B : Sample → Bool} {T : Sample → Recover.Test.Point.Addr}

def patch (d : Form m 160 (fun t => (T t).val))
    (v : Flag m 67 F) (x : Flag m 65 C) (y : Flag m 65 B) (k : ℕ) :
    Wiring m 196 (fun t => Recover.Test.Point.issue
      (Recover.Test.Point.patch (T t) (F t) (C t) (B t)) k) := by
  by_cases e : k < 16
  · interval_cases k
    · exact line 115 (Operation.fixed (.fill true))
    · exact line 116 (Operation.fixed (.xor (none,115) (none,113)))
    · exact line 117 (Operation.fixed (.and (none,112) (none,116)))
    · exact line 118 (Operation.fixed (.and (none,112) (none,113)))
    · exact line 119 (Operation.fixed (.and (none,118) (none,114)))
    · exact line 120 (Operation.fixed (.xor (none,115) (none,117)))
    · exact line 121 (Operation.fixed (.xor (none,115) (none,119)))
    · exact line 122 (fillBit x).widen
    · let step := Operation.choose ((Flag.yes v).widen (e:=194))
        (fillBit y).widen (Operation.fixed (.copy (none,96)))
      exact line 123 (step.rename (v:=fun t =>
        Recover.Test.Point.Operand.lower (if F t then .fill (B t) else .read ⟨96,by decide⟩))
        (by intro t _;split <;> rfl))
    · exact line 124 (Operation.fixed (.and (none,119) (none,122)))
    · exact line 125 (Operation.fixed (.and (none,121) (none,123)))
    · exact line 126 (Operation.fixed (.xor (none,124) (none,125)))
    · exact line 127 (Operation.fixed (.and (none,120) (none,126)))
    · exact line 116 (Operation.fixed (.and (none,117) (none,96)))
    · exact line 118 (Operation.fixed (.xor (none,116) (none,127)))
    · exact Wiring.write (d:=189) Wiring.clear (d.widen (e:=190)) (Operation.fixed (.copy (none,118)))
  exact (Wiring.clear (d:=195)).rename (by
    intro t
    rw [Recover.Test.Point.issue,List.getElem?_eq_none (show
      (Recover.Test.Point.patch (T t) (F t) (C t) (B t)).length ≤ k from Nat.le_of_not_gt e)])

end
end Gacs.Paper.Uniform.Live.Recover.Script

