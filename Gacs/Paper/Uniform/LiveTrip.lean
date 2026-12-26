module

public import Gacs.Paper.Uniform.LiveListen

/-! I → F. Literal fields of a §18.5 route. A stationary
bank is distinct from a one-wide stack. The direction is
computed from the two starts, never passed as advice. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

variable {m d e : ℕ} {α : Type} {a b : Sample → α} {p : Sample → Prop} [DecidablePred p]

def Form.branch (c : Test m d p) (f : α → ℕ)
    (t : Form m d (fun x => f (a x))) (u : Form m d (fun x => f (b x))) :
    Form m (d+2) (fun x => f (if p x then a x else b x)) :=
  (Form.choose (p := p) c t u).change (by intro x _; by_cases h : p x <;> simp [h])

def Flag.branch (c : Test m d p) (f : α → Bool)
    (t : Flag m d (fun x => f (a x))) (u : Flag m d (fun x => f (b x))) :
    Flag m (d+2) (fun x => f (if p x then a x else b x)) :=
  (Flag.choose (p := p) c t u).change (by intro x _; by_cases h : p x <;> simp [h])

def Place.stacked : Place → Bool
  | .stack _ => true
  | .bank _ => false

def Place.boxNo : Place → ℕ
  | .stack _ => 0
  | .bank n => n

structure Position (m d : ℕ) (v : Sample → Location) where
  start : Form m d (fun x => (v x).start)
  stack : Flag m d (fun x => (v x).place.stacked)
  box : Form m d (fun x => (v x).place.boxNo)
  width : Form m d (fun x => (v x).place.w)

namespace Position
variable {u v : Sample → Location} {r t : Sample → ℕ}

def wide (i : Form m (d+1) r) (n : Form m (d+1) t) :
    Position m (d+1) (fun x => ⟨r x,.stack (t x)⟩) :=
  ⟨i,Flag.bit true,Form.const 0,n⟩

def slim (n : Form m (d+1) t) (i : Form m (d+1) r) :
    Position m (d+1) (fun x => lane (t x) (r x)) :=
  ⟨i,Flag.bit false,n,Form.const 1⟩

def widen (a : Position m d u) (h : d ≤ e := by decide) : Position m e u :=
  ⟨a.start.widen h,a.stack.widen h,a.box.widen h,a.width.widen h⟩

def choose (c : Test m d p) (a : Position m d u) (b : Position m d v) :
    Position m (d+2) (fun x => if p x then u x else v x) :=
  ⟨Form.branch c Location.start a.start b.start,
    Flag.branch c (fun (t : Location) => t.place.stacked) a.stack b.stack,
    Form.branch c (fun (t : Location) => t.place.boxNo) a.box b.box,
    Form.branch c (fun (t : Location) => t.place.w) a.width b.width⟩

end Position

structure Trip (m d : ℕ) (v : Sample → Copy) where
  src : Position m d (fun x => (v x).src)
  dst : Position m d (fun x => (v x).dst)
  length : Form m d (fun x => (v x).length)

namespace Trip
variable {u v : Sample → Copy}

def widen (a : Trip m d u) (h : d ≤ e := by decide) : Trip m e u :=
  ⟨a.src.widen h,a.dst.widen h,a.length.widen h⟩

def choose (c : Test m d p) (a : Trip m d u) (b : Trip m d v) :
    Trip m (d+2) (fun x => if p x then u x else v x) := by
  refine ⟨?_,?_,Form.branch c Copy.length a.length b.length⟩
  · convert Position.choose (p := p) c a.src b.src using 1
    funext x; by_cases h : p x <;> simp [h]
  convert Position.choose (p := p) c a.dst b.dst using 1
  funext x; by_cases h : p x <;> simp [h]

def reverse (a : Trip m d u) : Trip m d (fun x => (u x).reverse) :=
  ⟨a.dst,a.src,a.length⟩

def direction (a : Trip m d u) : Flag m (d+3) (fun x => (u x).travel) :=
  Test.flag (a.src.start.le a.dst.start)

def out (a : Trip m d u) : Form m (d+1) (fun x => (u x).out) :=
  a.length.div a.src.width

def into (a : Trip m d u) : Form m (d+1) (fun x => (u x).into) :=
  a.length.div a.dst.width

def direct (a : Trip m (d+1) u) : Flag m (d+10) (fun x => (u x).direct) :=
  let eq := Flag.both (a.src.width.same (Form.const 1)) (a.dst.width.same (Form.const 1))
  let p := (a.src.start.widen (e := d+2) (by omega)).add a.out
  let q := (a.dst.start.widen (e := d+2) (by omega)).add a.into
  let ok := Test.either (p.le (a.dst.start.widen (by omega))) (q.le (a.src.start.widen (by omega)))
  Flag.either (Test.flag ok) (eq.widen (by omega))
end Trip

end
end Gacs.Paper.Uniform.Live
