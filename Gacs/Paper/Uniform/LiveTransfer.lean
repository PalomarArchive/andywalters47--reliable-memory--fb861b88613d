module

public import Gacs.Paper.Uniform.LiveStageText

/-! I → 19.5. Actual temporary expressions for the pre-tape
transfer. Source, destination and selection of D, utility,
Rand, the two adjacency indicators or order padding are
fixed by the tape geometry and the old age. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Template Table
open scoped Classical Template.Eval
noncomputable section

structure PinForm (m : ℕ) (p : Sample → Pins) where
  left : Flag m 67 (fun t => (p t).left)
  held : Flag m 67 (fun t => (p t).held)
  data : ∀ i : Fin 3, Flag m 74 (fun t => (p t).data i.val)
  adj : ∀ j, Flag m 67 (fun t => (p t).adj j)

variable {m : ℕ} (f : ℕ) {p : Sample → Pins} (a : PinForm m p)

namespace PinForm
def read : Flag m 84 (fun t => (plan f t).tap (elapsed t/(plan f t).slot) (p t)) :=
  let i := front m f
  let j := group m f
  let n := beginWord m f
  let middle := j.eq (Form.const 1)
  let l := Test.both middle (i.eq (n.add (Form.const 1)).widen)
  let r := Test.both middle (i.eq (n.add (Form.const 2)).widen)
  let left := Flag.choose r (a.adj true).widen (Flag.bit false)
  let side := Flag.choose l.widen (a.adj false).widen left
  let sel : Flag m 76 _ := Flag.choose middle.widen (a.data 1) (a.data 2)
  let arg : Flag m 78 _ := Flag.choose (j.eq (Form.const 0)).widen (a.data 0).widen sel
  (Flag.choose (i.le n.widen).widen arg side.widen).widen

def carry : Flag m 86 (fun t => (plan f t).relay (Boot.ordinal t) (elapsed t) (p t)) :=
  Flag.choose ((statement m).widen.eq (front m f)).widen (a.read f) a.left.widen

def latch : Flag m 88 (fun t => ((plan f t).move (Boot.ordinal t) (elapsed t) (p t)).2) :=
  Flag.choose (p := fun t => (plan f t).stamp (Boot.ordinal t) (elapsed t))
    (stamp m f).widen (a.carry f) a.held.widen

def next : Painted m 94 (fun t => (plan f t).move (Boot.ordinal t) (elapsed t) (p t)) :=
  paint (pair (a.carry f).widen (a.latch f))

end PinForm
end
end Gacs.Paper.Uniform.Live.Desk
