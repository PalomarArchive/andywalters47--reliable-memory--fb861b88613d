module

public import Gacs.Paper.Frontier.HueKept

/-! §§19.5, 21.4. A present upper letter has the color of every cell of the row from which it was captured. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Desk Template Live.Parity
open Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {z : ℤ} {t u : Time} {i : ℕ}

include a in
theorem captured_hue (on : j.U.L.present (decoded j.r j.h z t)) (cap : captures j.r j.h z u)
    (word : decoded j.r j.h z t = content j.r.tracks (block j.s j.L j.h z u)) (at' : i < j.s.Q) :
    (stateRow j.r j.h z u i).color = Upper.hue (s:=j.s.next) (k:=Upper.aux j.s (a.design.slots j.n)) (decoded j.r j.h z t) := by
  have there := Eq.mp (congrArg j.U.L.present word) on
  have old : (letter j.r.tracks (block j.s j.L j.h z u)).2.1.kind ≠ .vac := fun gone =>
    there ((content_kind a j).trans gone)
  have hue := congrArg (Upper.hue (s:=j.s.next) (k:=Upper.aux j.s (a.design.slots j.n))) (word.trans (content_dye a j old))
  exact ((same_color cap.1.2.2.1.1 at').trans (same_color cap.1.2.2.1.1 (ink_on a j)).symm).trans hue.symm

include a in
/-- The same for the word on the captured row itself. -/
theorem row_hue (there : j.U.L.present (content j.r.tracks (block j.s j.L j.h z u))) (cap : captures j.r j.h z u)
    (at' : i < j.s.Q) :
    (stateRow j.r j.h z u i).color =
      Upper.hue (s:=j.s.next) (k:=Upper.aux j.s (a.design.slots j.n)) (content j.r.tracks (block j.s j.L j.h z u)) := by
  have old : (letter j.r.tracks (block j.s j.L j.h z u)).2.1.kind ≠ .vac := fun gone =>
    there ((content_kind a j).trans gone)
  have hue := congrArg (Upper.hue (s:=j.s.next) (k:=Upper.aux j.s (a.design.slots j.n))) (content_dye a j old)
  exact ((same_color cap.1.2.2.1.1 at').trans (same_color cap.1.2.2.1.1 (ink_on a j)).symm).trans hue.symm

end
end Gacs.Paper.Frontier.WorkBand
