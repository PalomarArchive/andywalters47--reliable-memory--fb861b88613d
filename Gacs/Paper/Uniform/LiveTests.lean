module

public import Gacs.Paper.Uniform.LiveSelect

/-! I → F. Adjacent mail ordering and exact stamp equality
use all five fields. Acknowledgment is never inferred from
the address alone. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Template
open scoped Classical
noncomputable section
variable {m d : ℕ}

def Form.same {a b : Sample → ℕ} (u : Form m d a) (v : Form m d b) :
    Flag m (d+4) (fun x => a x == b x) :=
  (Test.flag (u.eq v)).change (by intro _ _; apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr; simp)

def Flag.beq {a b : Sample → Bool} (u : Flag m d a) (v : Flag m d b) :
    Flag m (d+4) (fun x => a x == b x) :=
  (Test.flag (Flag.same u v)).change
    (by intro _ _; apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr; simp)

def Tag.same {a b : Sample → Stamp} (u : Tag m d a) (v : Tag m d b) :
    Flag m (d+8) (fun x => a x == b x) :=
  Flag.both ((u.origin.same v.origin).widen (by omega))
    (Flag.both ((u.target.same v.target).widen (by omega))
      (Flag.both ((u.posted.same v.posted).widen (by omega))
        (Flag.both (Flag.beq u.flag v.flag) (Flag.beq u.adj v.adj))))

def Form.near {a b : Sample → ℕ} (j : Bool)
    (u : Form m (d+1) a) (v : Form m (d+1) b) :
    Flag m (d+6) (fun x => Live.near j (a x) (b x)) := by
  cases j
  · exact Test.flag (Test.both ((v.le u).widen (by omega))
      (Form.le (u.widen (by omega)) (v.add (Form.const 1))))
  exact Test.flag (Test.both ((u.le v).widen (by omega))
    (Form.le (v.widen (by omega)) (u.add (Form.const 1))))

namespace Packet
variable {a b : Sample → Letter}

def same (u : Packet m (d+1) a) (v : Packet m (d+1) b) :
    Flag m (d+12) (fun x => a x == b x) :=
  let equal := Flag.beq u.seen v.seen
  let cmp := u.tag.same v.tag
  let absent := Flag.neg u.seen
  let body := Flag.either (absent.widen (by omega)) cmp
  (Flag.both (equal.widen (by omega)) body).change (by
    intro x _
    dsimp only
    rcases u.exact x with h|h <;> rcases v.exact x with l|l <;>
      rw [h,l] <;> rfl)

def inOrder (k : Bool) (u : Packet m (d+1) a) (v : Packet m (d+1) b) :
    Flag m (d+9) (fun x => ordered k (a x) (b x)) :=
  let haveBoth := Flag.both u.seen v.seen
  let close := Flag.both (Form.near k u.tag.origin v.tag.origin)
    (Form.near k u.tag.target v.tag.target)
  (Flag.choose ((Flag.yes haveBoth).widen (by omega)) close (Flag.bit true)).change (by
    intro x _
    dsimp only
    rcases u.exact x with h|h <;> rcases v.exact x with l|l <;> rw [h,l] <;> rfl)

end Packet

end
end Gacs.Paper.Uniform.Live
