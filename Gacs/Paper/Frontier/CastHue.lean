module

public import Gacs.Paper.Frontier.HueKept
public import Gacs.Paper.Frontier.WorkBandMachine

/-! §§19.5, 21.4. The members of the working row have the color of the center of the simulated call, and so of its result. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Desk Template Live.Parity
open Stage Stage.Ballot Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi u : Time} {i : ℕ}

theorem machine_hue : (atMachine a j o lo hi).center.2.1.core.val.color = rowHue j o lo := by
  have same {t : Level} {k : ℕ} (c : Bool) (z : Ten.Input (Upper.Letter t k)) :
    (Upper.dress c z).center.2.1.core.val.color = c := rfl
  exact same _ _

theorem cast_hue (row : members j.r j.h o u) (same : rowHue j o u = rowHue j o lo) (on : i < j.s.Q)
    {z : Control.D j.s.next}
    (act : Control.Follows (Fourteen.ports (Control.alphabet j.s.next) (Upper.select (atMachine a j o lo hi))) z)
    (old : (atMachine a j o lo hi).center.2.1.kind.live) (new : z.kind ≠ .vac) :
    (j.data (Nineteen.place j.s o i) u).core.val.color = z.core.val.color :=
  ((members_hue row (ink_on a j) on).trans (same.trans (machine_hue a j (hi:=hi)).symm)).trans (act.live_hue old new).symm

end
end Gacs.Paper.Frontier.WorkBand
