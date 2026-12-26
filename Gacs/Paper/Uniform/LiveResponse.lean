module

public import Gacs.Paper.Uniform.LiveScreen
public import Gacs.Paper.Uniform.LiveCut

/-! I → §19.5. All output coordinates at once, from the
old bits of the served cell rows. The command, D and utility
fields are the same machine output. Each physical source
address is one plus its zero-based output index. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Template Access
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

def answer (w : Writer) (z : Sample) : Word z.q :=
  runRules (w.rules calls) z.F z.triple

private theorem allBits (w : Writer) (z : Sample) (A : ℕ) (row : Eval.Display) (last : ℕ)
    (h : Fabric.affordable A z.bottom z.slots.utility)
    (r : Run Uniform.device (Eval.input w z A) (length w z A) row)
    (u : Uniform.windows Uniform.device (length w z A) row (time w z A) last)
    (i : Fin z.q) : row last (1+(i.val:ℤ)) 1 = binaryLetter (answer w z i) := by
  have c := w.computes calls (Fabric.multiplier A z.bottom.plan.h) z.bottom z.slots
    (Fabric.narrow _ _ _ A h)
  exact r.reads (c.2 z.triple) u i

def display (z : Sample) (row : ℤ → Sample) : Word z.q :=
  fun i => (Access.current (row (1+(i.val:ℤ))).blur).bit

private theorem visible (x : Sample) (b : Bool) (h : tape (read x) 1 = binaryLetter b) :
    (Access.current x.blur).bit = b := by
  change (true && decide (tape (read x) 1 = binaryLetter true)) = b
  rw [h]
  cases b <;> decide

namespace Service
variable {p : Plan} {m : ℕ} {v : Literal p m} {z : Sample} {A : ℕ}
  (w : Service v z A) (j : Job v z) (h : Fabric.affordable A z.bottom z.slots.utility)

include w j h

theorem output : display z (w.row w.last) = answer (machine v) z := by
  funext i
  have a := w.screen j
  have b := allBits (machine v) z A w.table w.last h a.run a.windows i
  rw [table,min_self] at b
  exact visible _ _ b

end Service
end
end Gacs.Paper.Uniform.Live.Desk

