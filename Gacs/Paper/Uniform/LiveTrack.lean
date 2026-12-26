module

public import Gacs.Paper.Uniform.LiveCourier

/-! I → F. Unless a prescribed post has priority, the old
courier either advances, stays, or is cleared. The vacancy,
edge and ordering tests all have literal expressions. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Trip
open Template
open scoped Classical
noncomputable section
variable {m : ℕ} {c : Sample → Copy} (r : Trip m 144 c)

def inner : Form m 150 (fun x => (c x).inner) :=
  ((Form.const 30).add r.direction).box (Flag.bit false)

def starts : Flag m 150 (fun x => (c x).start (Boot.ordinal x)) :=
  Test.flag (Test.both (((r.src.start.le (Access.ordinal m).widen)).widen)
    (Form.lt (Access.ordinal m).widen (r.src.start.widen (e := 145) |>.add r.out)))

def ends : Flag m 150 (fun x => (c x).finish (Boot.ordinal x)) :=
  Test.flag (Test.both (((r.dst.start.le (Access.ordinal m).widen)).widen)
    (Form.lt (Access.ordinal m).widen (r.dst.start.widen (e := 145) |>.add r.into)))

def front (back : Bool) : Flag m 153 (fun x =>
    if back then (c x).back (Boot.ordinal x) else (c x).first (Boot.ordinal x)) :=
  let last := ((r.src.start.widen (e := 145)).add r.out).sub (Form.const 1)
  let a := r.src.start.widen (e := 147)
  by
    cases back
    · exact ((Access.ordinal m).widen (e := 149)).same (Form.choose (Flag.yes r.direction) last a)
    exact ((Access.ordinal m).widen (e := 149)).same (Form.choose (Flag.yes r.direction) a last)

def highEnd : Form m 149 (fun x => (c x).top) :=
  Form.choose (Flag.yes r.direction) ((r.src.width.sub (Form.const 1)).widen) (Form.const 0)

def lowEnd : Form m 149 (fun x => (c x).bottom) :=
  Form.choose (Flag.yes r.direction) (Form.const 0) ((r.src.width.sub (Form.const 1)).widen)

def next : Form m 149 (fun x => (c x).next (Boot.ordinal x)) :=
  Form.choose (Flag.yes r.direction) (((Access.ordinal m).add (Form.const 1)).widen)
    (((Access.ordinal m).sub (Form.const 1)).widen)

variable {a b : Sample → Letter}

def order (u : Packet m 149 a) (v : Packet m 149 b) (back : Bool) :
    Flag m 159 (fun x => ordered (if back then !(c x).travel else (c x).travel) (a x) (b x)) :=
  (Flag.choose (Flag.yes r.direction).widen (Packet.inOrder (!back) u v)
    (Packet.inOrder back u v)).change (by
      intro x _
      dsimp only
      cases (c x).travel <;> cases back <;> rfl)

def fits (t : Packet m 149 a) : Flag m 156 (fun x =>
    Live.before .guarded ⟨Boot.ordinal x,0,true,true,false,false,false⟩
      (c x).travel true (a x) (c x).travel) :=
  let j := (Access.ordinal m).widen (e := 149)
  let k := t.tag.target
  let cmp := Flag.choose (Flag.yes r.direction).widen (Test.flag (j.le k)) (Test.flag (k.le j))
  (Flag.either (Flag.neg t.seen).widen cmp).change (by
    intro x _
    dsimp only
    rcases t.exact x with h|h <;> rw [h]
    · apply congrArg Bool.toNat
      apply Bool.eq_iff_iff.mpr
      cases (c x).travel <;> simp [Live.before,dir]
    cases (c x).travel <;> rfl)

def vacant (u : Packet m 149 a) (v : Packet m 149 b) :
    Flag m 164 (fun x => Copy.vacant (a x) (Boot.ordinal x) (b x)) :=
  let absent := Flag.neg u.seen
  let atDst := (u.widen (e := 153)).any (fun x z => z.target == Boot.ordinal x)
    (u.tag.target.same (Access.ordinal m).widen |>.widen)
  (Flag.either (Flag.either absent.widen (u.same v)) atDst.widen).change (by
    intro x _; dsimp only; cases a x <;> rfl)

variable {e : Sample → Letter}

def step (old : Packet m 149 a) (left : Packet m 149 b) (right : Packet m 149 e) :
    Action m 170 (fun x => (c x).move (Boot.ordinal x) (a x) (b x) (e x)) :=
  let bad := Flag.neg (Flag.both (r.fits old).widen (r.order old right false))
  let take := Flag.both (Flag.both (vacant old right) (r.fits left).widen)
    (r.order old left true).widen
  let act := Action.orClear (left.widen (e := 150)) r.inner
  Action.choose (Flag.yes bad).widen Action.clear
    (Action.choose (Flag.yes take) ((act.widen (n := 166)).rename (by intro x; cases b x <;> rfl)) Action.keep)

end
end Gacs.Paper.Uniform.Live.Trip
