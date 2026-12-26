module

public import Gacs.Paper.Frontier.ReceiptPreserveStrip

/-! §19.5. Re-read off the exceptional pitches. An intact codeword or the exact erased reference stays semantically unchanged. Acceptance by itself is not a coding hypothesis. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Loading Loading.Post
namespace Preserve
variable {s : Level} {r : ℕ}
set_option maxRecDepth 2400

variable (ok : Scale s.plan r) (room : Ribbon.Room s r)

def Exact (ok : Scale s.plan r) (ink : Ribbon.Ink) :=
  ∃ bits, Ribbon.wordAt (Height.checks s) (degree s r) Slot.util ink =
    (RS.binaryCode (n:=Height.checks s) (t:=4) (degree s r) (header_room s ok)).encode bits

theorem empty : Exact ok (fun _ _ => false) :=
  ⟨_,(Recover.blankEncode (header_room s ok)).symm⟩

theorem trueWord {ink : Ribbon.Ink} {z : Upper.Raw s (Ribbon.Solo s)}
    (correct : Ribbon.wordAt (Height.checks s) (degree s r) Slot.util ink =
      Ribbon.canonical ok z) : Exact ok ink := ⟨_,correct⟩

theorem read {base : Fin 2 → ℕ} {x y : Ribbon.Ink}
    (good : readOff s base x y) (reference : Exact ok y) :
    Ribbon.readBand room Slot.util x = Ribbon.readBand room Slot.util y := by
  obtain ⟨m,eq⟩ := reference
  have bound := covered ok good
  rw [eq] at bound
  have same :
      RS.Wire.decode (n:=Height.checks s) (t:=4)
        (Ribbon.wordAt (Height.checks s) (degree s r) Slot.util x) =
      RS.Wire.decode (n:=Height.checks s) (t:=4)
        (Ribbon.wordAt (Height.checks s) (degree s r) Slot.util y) := by
    rw [eq,RS.Wire.decode_exact (header_room s ok),RS.Wire.decode_exact (header_room s ok),
      (RS.binaryCode _ _).inverse]
    exact RS.binary_corrects _ _ _ _ bound
  unfold Ribbon.readBand Ribbon.corrected Ribbon.direct
  rw [same]

end Preserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

