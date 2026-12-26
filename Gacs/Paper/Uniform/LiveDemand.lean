module

public import Gacs.Paper.Uniform.LiveStencil

/-! I → F. The clock and the complete input and output
locations of a distributed coding call. The level and cell
address are the existing ones, not an extra read port.
No encoded bit or answer is carried by this interface. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

def Scope.number : Scope → ℕ
  | .complement => 0
  | .payload j => 1+j.toNat
  | .adjacent j => 3+j.toNat
  | .result => 5
  | .random => 6
  | .color => 7

def Track.number : Track → ℕ
  | .bank _ _ => 0
  | .cpt => 1
  | .adjacency j => 2+j.toNat
  | .adjArgument j => 4+j.toNat
  | .rand => 6
  | .color => 7

def Track.slot : Track → ℕ
  | .bank j _ => j
  | _ => 0
def Track.start : Track → ℕ
  | .bank _ k => k
  | _ => 0

structure TapeName (m d : ℕ) (u : Sample → Track) where
  name : Form m d (fun x => (u x).number)
  slot : Form m d (fun x => (u x).slot)
  start : Form m d (fun x => (u x).start)

variable {m d e : ℕ} {p : Sample → Prop} [DecidablePred p]

namespace TapeName
variable {u v : Sample → Track} {a b : Sample → ℕ}

def widen (a : TapeName m d u) (h : d ≤ e := by decide) : TapeName m e u :=
  ⟨a.name.widen h,a.slot.widen h,a.start.widen h⟩

def fixed (a : Track) : TapeName m (d+1) (fun _ => a) :=
  ⟨Form.const a.number,Form.const a.slot,Form.const a.start⟩

def bank (i : Form m (d+1) a) (k : Form m (d+1) b) :
    TapeName m (d+1) (fun x => .bank (a x) (b x)) := ⟨Form.const 0,i,k⟩

def full (i : Form m (d+1) a) : TapeName m (d+1) (fun x => whole (a x)) :=
  bank i (Form.const 0)

def choose (c : Test m d p) (a : TapeName m d u) (b : TapeName m d v) :
    TapeName m (d+2) (fun t => if p t then u t else v t) :=
  ⟨Form.branch c Track.number a.name b.name,
   Form.branch c Track.slot a.slot b.slot,
   Form.branch c Track.start a.start b.start⟩

def rename (a : TapeName m d u) (h : ∀ t, u t = v t) : TapeName m d v := (funext h) ▸ a

end TapeName

structure Demand (m d : ℕ) (u : Sample → Need) where
  sameLevel : ∀ x, (u x).level = x.s
  sameAddr : ∀ x, (u x).addr = (Access.current x).head.addr
  tick : Form m d (fun x => (u x).age)
  scope : Form m d (fun x => (u x).scope.number)
  read : Flag m d (fun x => (u x).decode)
  input : TapeName m d (fun x => (u x).input)
  output : TapeName m d (fun x => (u x).output)

namespace Demand
variable {u v : Sample → Need}

def widen (a : Demand m d u) (h : d ≤ e := by decide) : Demand m e u :=
  ⟨a.sameLevel,a.sameAddr,a.tick.widen h,a.scope.widen h,
    a.read.widen h,a.input.widen h,a.output.widen h⟩

def choose (c : Test m d p) (a : Demand m d u) (b : Demand m d v) :
    Demand m (d+2) (fun t => if p t then u t else v t) :=
  ⟨by intro t; split; exact a.sameLevel t; exact b.sameLevel t,
   by intro t; split; exact a.sameAddr t; exact b.sameAddr t,
   Form.branch c Need.age a.tick b.tick,
   Form.branch c (fun t : Need => t.scope.number) a.scope b.scope,
   Flag.branch c Need.decode a.read b.read,
   (TapeName.choose c a.input b.input).rename (by intro t; by_cases h : p t <;> simp [h]),
   (TapeName.choose c a.output b.output).rename (by intro t; by_cases h : p t <;> simp [h])⟩

end Demand
end
end Gacs.Paper.Uniform.Live
