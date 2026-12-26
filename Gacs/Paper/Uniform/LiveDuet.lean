module

public import Gacs.Paper.Uniform.LiveCarry

/-! I → F. Expressions for a payload copy and for a
local or peer reference. An absent post disables the pair,
whereas a source with no side is a local read. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

abbrev Pair := Option (ℕ × ℕ)
abbrev Move := Option (Bool × ℕ)
def placeOf (z : Move) : Ref := (z.map Prod.fst,(z.getD (false,0)).2)

structure Duo (m d : ℕ) (v : Sample → Pair) where
  present : Flag m d (fun x => (v x).isSome)
  piece : Form m d (fun x => ((v x).getD (0,0)).1)
  slot : Form m d (fun x => ((v x).getD (0,0)).2)

structure Link (m d : ℕ) (v : Sample → Ref) where
  peer : Flag m d (fun x => (v x).1.isSome)
  direction : Flag m d (fun x => (v x).1.getD false)
  index : Form m d (fun x => (v x).2)

variable {m d e : ℕ} {p : Sample → Prop} [DecidablePred p]
  {a b : Sample → ℕ} {j : Sample → Bool}

namespace Duo
variable {u v : Sample → Pair}

def widen (a : Duo m d u) (h : d ≤ e := by decide) : Duo m e u :=
  ⟨a.present.widen h,a.piece.widen h,a.slot.widen h⟩

def none : Duo m (d+1) (fun _ => Option.none) :=
  ⟨Flag.bit false,Form.const 0,Form.const 0⟩

def pair (x : Form m (d+1) a) (y : Form m (d+1) b) :
    Duo m (d+1) (fun t => some (a t,b t)) := ⟨Flag.bit true,x,y⟩

def choose (c : Test m d p) (x : Duo m d u) (y : Duo m d v) :
    Duo m (d+2) (fun t => if p t then u t else v t) :=
  ⟨Flag.branch c Option.isSome x.present y.present,
    Form.branch c (fun r : Pair => (r.getD (0,0)).1) x.piece y.piece,
    Form.branch c (fun r : Pair => (r.getD (0,0)).2) x.slot y.slot⟩

def rename (x : Duo m d u) (h : ∀ t, Shape m t → u t = v t) : Duo m d v :=
  ⟨x.present.change (by intro t k; dsimp only; rw [h t k]),
   x.piece.change (by intro t k; rw [h t k]),
   x.slot.change (by intro t k; rw [h t k])⟩

end Duo

namespace Link
variable {u v : Sample → Ref} {f g : Sample → Move}

def widen (a : Link m d u) (h : d ≤ e := by decide) : Link m e u :=
  ⟨a.peer.widen h,a.direction.widen h,a.index.widen h⟩

def fixed (r : Ref) : Link m (d+1) (fun _ => r) :=
  ⟨Flag.bit r.1.isSome,Flag.bit (r.1.getD false),Form.const r.2⟩

def home (x : Form m (d+1) a) : Link m (d+1) (fun t => (none,a t)) :=
  ⟨Flag.bit false,Flag.bit false,x⟩

def remote (k : Flag m (d+1) j) (x : Form m (d+1) a) :
    Link m (d+1) (fun t => (some (j t),a t)) := ⟨Flag.bit true,k,x⟩

def rename (x : Link m d u) (h : ∀ t, u t = v t) : Link m d v :=
  (funext h) ▸ x

def choose (c : Test m d p) (x : Link m d u) (y : Link m d v) :
    Link m (d+2) (fun t => if p t then u t else v t) :=
  ⟨Flag.branch c (fun r : Ref => r.1.isSome) x.peer y.peer,
    Flag.branch c (fun r : Ref => r.1.getD false) x.direction y.direction,
    Form.branch c Prod.snd x.index y.index⟩

def fork (c : Test m d p) (x : Link m d (fun t => placeOf (f t)))
    (y : Link m d (fun t => placeOf (g t))) :
    Link m (d+2) (fun t => placeOf (if p t then f t else g t)) :=
  (choose c x y).rename (by intro t; by_cases h : p t <;> simp [h])

end Link
end
end Gacs.Paper.Uniform.Live
