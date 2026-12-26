module

public import Gacs.Paper.Uniform.LiveGuard

/-! I → F. Range-check both payload requests, every peer
move and every active operand. In particular, a local
reference to slot zero has a zero low field, not a peer. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template Twelve Twenty
open scoped Classical
noncomputable section

def Names.count (m : ℕ) : Form m 1 (fun t => mailCount t.bottom) :=
  (Form.const m).change (fun _ k => k.1.symm)

variable {m : ℕ}
namespace Duo

theorem value (s : Level) (p : Pair) :
    (if (p.isSome && decide ((p.getD (0,0)).1 < s.next.P ∧
        (p.getD (0,0)).2 < mailCount s)) then
      1+2*((p.getD (0,0)).1 + 2^Bus.payloadBits s * (p.getD (0,0)).2) else 0) =
      Bus.putPair (s := s) (Orders.pick s p) := by
  rcases p with _|⟨i,j⟩
  · rfl
  by_cases h : i < s.next.P <;> by_cases k : j < mailCount s <;>
    simp [Orders.pick,Orders.small,h,k,Bus.putPair]

def offer {a : Sample → Pair} (q : Duo m 232 a) :
    Form m 239 (fun t => Bus.putPair (s := t.bottom) (Orders.pick t.bottom (a t))) :=
  let bound := Test.both (q.piece.lt (Names.members m).widen) (q.slot.lt (Names.count m).widen)
  let live := Flag.both q.present.widen (Test.flag bound)
  let x := q.piece.widen.add ((Names.payload m).widen.mul q.slot)
  let y := Form.add (Form.const 1) ((Form.const 2).mul x)
  (Form.choose (Flag.yes live) y.widen (Form.const 0)).change
    (fun t _ => value t.bottom (a t))

end Duo

namespace Link

theorem moveValue (s : Level) (a : Move) :
    (if ((placeOf a).1.isSome && decide ((placeOf a).2 < mailCount s))
      then 1+2*((placeOf a).1.getD false).toNat+4*(placeOf a).2 else 0)
      = Bus.putMove (s := s) (Orders.shift s a) := by
  rcases a with _|⟨j,i⟩
  · rfl
  by_cases h : i < mailCount s <;> simp [placeOf,Orders.shift,Orders.small,h,Bus.putMove]

def shift {a : Sample → Move} (r : Link m 232 (fun t => placeOf (a t))) :
    Form m 238 (fun t => Bus.putMove (s := t.bottom) (Orders.shift t.bottom (a t))) :=
  let live := Flag.both r.peer.widen (Test.flag (r.index.lt (Names.count m).widen))
  let low := Form.add (Form.const 1) ((Form.const 2).mul r.direction)
  let high := Form.mul (Form.const 4) r.index
  (Form.choose (Flag.yes live) (low.add high.widen).widen (Form.const 0)).change
    (fun t _ => moveValue t.bottom (a t))

def val (r : Ref) := (if r.1.isSome then 1+(r.1.getD false).toNat else 0)+4*r.2

def number {a : Sample → Ref} (r : Link m 232 a) :
    Form m 236 (fun t => val (a t)) :=
  let tag := Form.choose (Flag.yes r.peer).widen ((Form.const 1).add r.direction) (Form.const 0)
  tag.add ((Form.const 4).mul r.index).widen

theorem put (s : Level) (a : Ref) (k : a.2 < mailCount s) :
    Bus.putSource (s := s) (a.1,⟨a.2,k⟩) = val a := by
  cases a with
  | mk v i => cases v <;> rfl

end Link
end
end Gacs.Paper.Uniform.Live
