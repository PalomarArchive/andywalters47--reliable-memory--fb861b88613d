module

public import Gacs.Paper.Uniform.LiveFence
public import Gacs.Paper.Uniform.LiveDispatch

/-! §9.9 → §18.1. A charged writeback test on a packet. The new
depth is 129 inside the existing allowance of 170 at rackOut. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Twelve Template
open scoped Classical
noncomputable section

variable {m : ℕ} {u : Sample → Letter}

def indexTest (v : Packet m 122 u) :
    Test m 127 (fun x => indexed x.s (v.data x)) := by
  let q : Form m 1 (fun x => x.s.Q) := Form.use sizeQ
  exact Test.both (v.tag.origin.eq v.tag.target)
    ((v.tag.target.lt q.widen).widen (e:=126))

def screenWrite (md : Reading) (v : Packet m 122 u) :
    Packet m 129 (fun x => fence x.s md (u x)) := by
  cases md with
  | literal => exact v.widen
  | guarded =>
    exact (Packet.choose (p:=fun x => indexed x.s (v.data x)) (indexTest v)
      v.widen Packet.absent).rename (by
        intro x
        rcases v.exact x with h|h
        · rw [h]; rfl
        rw [h]; split <;> rfl)

end
end Gacs.Paper.Uniform.Live.Access

