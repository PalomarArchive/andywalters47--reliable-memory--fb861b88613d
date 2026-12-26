module

public import Gacs.Paper.Frontier.Bridge
public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandCoverage
public import Gacs.Paper.Frontier.WorkBandBoth

/-! §§19–20. Use the installed reader on the captured block and the two physical mail blocks, with the same correction, fallback and masking as the upper state. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle

/-- A masked side supplies the actual vacancy, including its header.
A side in contact shows the color of the center.
This uses no assumption of exact codewords at any of the three sources. -/
def intended (j : Stage D δ) (e : j.Task) (m : Twenty.Receipt j.s j.L.S) :=
  Upper.dress (j.hueOf (Nineteen.content j.r.tracks (block j.s j.L j.h e.x e.u)))
    (Twenty.answer j.r (Nineteen.content j.r.tracks (block j.s j.L j.h e.x e.u)) m)

variable (goal : Goal) {j : Stage (Assembly.receiver.design goal) goal.val} (e : j.Task)

theorem taskContent (init : j.startBirth) :
    decoded j.r j.h e.x e.u = Nineteen.content j.r.tracks (block j.s j.L j.h e.x e.u) := by
  have stamp := Loading.Post.firstCut (Ribbon.receiver305 goal) j e (Assembly.receiver.room goal) init
  exact e.before.2.2.trans (Nineteen.retained_at j.gridline stamp.self)

/-- The word of a task is occupied. -/
theorem taskOld (init : j.startBirth) :
    (Nineteen.content j.r.tracks (block j.s j.L j.h e.x e.u)).2.1.kind ≠ .vac :=
  taskContent goal e init ▸ e.event.2.1

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
