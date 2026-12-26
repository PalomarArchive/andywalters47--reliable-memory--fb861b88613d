module

public import Gacs.Paper.Frontier.RecoverWritten

/-! The two malformed cases normalize only their control prefix.
Draw and utility still come from the recovered message. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Twelve Twenty
open scoped Classical
noncomputable section
set_option maxRecDepth 3400
variable (s : Level) (a : Upper.Sizes) (w : LetterRead.HeadWord s a)

theorem invalidControl (bad : ¬ ∃ d, Binary.code d = LetterRead.ctl s a w)
    (p : Packets s a.packet) :
    LetterRead.raw s a w p =
      (LetterRead.draw s a w,Control.Natal.print s.next false,(a.bus s).join (LetterRead.util s a w) p) := by
  rw [← exactRaw]
  exact malformed s a w bad p

theorem invalidVacancy (vac : (LetterRead.fetch s a w).kind = .vac)
    (draw : LetterRead.draw s a w = true) (p : Packets s a.packet) :
    LetterRead.raw s a w p =
      (true,Control.Natal.print s.next false,(a.bus s).join (LetterRead.util s a w) p) := by
  rw [← exactRaw,interpret,exactFetch]
  simp only [ite_eq_left vac,draw,ite_true]
  rfl

theorem validVacancy (vac : (LetterRead.fetch s a w).kind = .vac)
    (draw : LetterRead.draw s a w = false) (p : Packets s a.packet) :
    LetterRead.raw s a w p = Upper.vacancy s.next (Upper.aux s a) := by
  rw [← exactRaw,interpret,exactFetch]
  simp only [ite_eq_left vac,draw,Bool.false_eq_true,ite_false]

end
end Gacs.Paper.Frontier.Ribbon
