module

public import Gacs.Paper.Uniform.AtLevel
public import Gacs.Paper.Uniform.Requests
public import Gacs.Paper.Uniform.Plain

/-! I → F. Close the request pair for the actual Control.step.
Parameters are exactly settings. The caller chooses one fixed
§19 writer and one width coefficient before choosing a level.
No exposed premise is a control transition or interpreter. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Twelve Frontier
open scoped Classical
noncomputable section

variable (v : Writer) (W : ℕ)

/-- All output control fields on all levels, under the original
§10 mask. The decoder, command and packet effect are those of
the actual frame, with no external call to the specification
on the executing side of this equality. -/
theorem instruction (s : Level) (a : Upper.Sizes) (i : Ten.Input (Upper.Raw s a))
    (h : Ten.clean (Upper.alphabet s.next (Upper.aux s a)) i) :
    Upper.project s a (Upper.tr s a (v.rules calls) (settings s a) i) =
      Upper.send s a (v.rules calls) (settings s a) i :=
  v.correct calls s a i h

/-- One concrete program instance carries the previous latch,
keeps the previous low utility beneath the My-rules registers and performs no packet move on
occupied updates. This only witnesses executability of the
controller. It does not implement the §19 selection of
new data or the physical execution of a strip. -/
theorem control_only (s : Level) (a : Upper.Sizes) (i : Ten.Input (Upper.Raw s a))
    (h : Ten.clean (Upper.alphabet s.next (Upper.aux s a)) i) :
    Upper.project s a (Upper.tr s a (plain.rules calls) (settings s a) i) =
      Upper.send s a (plain.rules calls) (settings s a) i :=
  instruction plain s a i h

/-- The exact strip declaration and instruction of the one
design. The tape must fit, the clock must pay, and the utility
and charged operation descriptors must satisfy the stated scalar bound. -/
theorem execute (p : Design) (n : ℕ) (fixed : p.program = v.source calls W)
    (args : p.args n = settings (p.lev n) (p.slots n))
    (h : v.fits calls W (p.lev n) (p.slots n))
    (room : (v.reserve calls W (p.lev n) (p.slots n)).space+1 ≤ (p.lev n).Q)
    (time : 3*(v.reserve calls W (p.lev n) (p.slots n)).time ≤ (p.lev n).compute) :
    let f := p.frame n (v.reserve calls W (p.lev n) (p.slots n)) room time
    Twenty.compiled p.program f ∧ Twenty.instruction p.program f :=
  v.ready calls W p n fixed args h room time

end
end Gacs.Paper.Uniform.Template
