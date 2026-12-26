module

public import Gacs.Paper.Frontier.RecoverMend

/-! §19.5. The validator and rewriter deliver the installed reader's narrow input on every pitch after the solved systematic prefix has reached register 96. No validity assumption on the input word. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
open Gacs.Paper.Uniform Live
section
set_option synthInstance.maxSize 1024

open Live.Parity Live.Recover.Test
set_option maxRecDepth 3000
variable {s : Level} {r l : ℕ} {x : Parity.Trace} {t : ℕ}

def selectJob (q : Level) (H : ℕ) (d : Point.Addr) :=
  finalize q H d (blankAt q) (idleAt q)

theorem postprocess {a : Upper.Sizes} {w : LetterRead.HeadWord s a} {d : Point.Addr}
    (p : Plays (Binary.width s.next+a.utility+1) x t (bill (Binary.width s.next+a.utility+1))
      (selectJob s.next (Binary.width s.next+a.utility+1) d))
    (input : ∀ i : Fin (Binary.width s.next+a.utility+1), x t i.val rawSlot = w i)
    (z : Twenty.Packets s a.packet) (j : Fin (Binary.width s.next+a.utility+1)) :
    x (t+bill (Binary.width s.next+a.utility+1)) j.val d.val =
      Desk.narrow (s:=s) (a:=a) (interpret s a w z) j := by
  have h : ∀ i < Binary.width s.next+a.utility+1, x t i rawSlot = bitLine w i := by
    intro i e
    exact (input ⟨i,e⟩).trans (onPitch w ⟨i,e⟩).symm
  have r : bitLine w (Binary.width s.next+a.utility+1-1) = LetterRead.draw s a w :=
    onPitch w (Fin.natAdd (Binary.width s.next+a.utility) 0)
  rw [← issuedHeader s a w z,delivered p h (by omega) j.isLt,r,onPitch]
  exact actualPatch w (flags s a w) j

theorem normalizedAt {room : Room s r} {ink : Ink} {d : Point.Addr}
    (p : Plays (Recover.panel s Access.fixed) x t (bill (Recover.panel s Access.fixed))
      (selectJob s.next (Recover.panel s Access.fixed) d))
    (input : ∀ i : Fin (Recover.panel s Access.fixed),
      x t i.val rawSlot = corrected room l ink i)
    (j : Fin (Recover.panel s Access.fixed)) :
    x (t+bill (Recover.panel s Access.fixed)) j.val d.val = normalized room l ink j :=
  postprocess (s:=s) (a:=Solo s) (w:=corrected room l ink) p input (WidthZero.empty _) j

end
end Gacs.Paper.Frontier.Ribbon

