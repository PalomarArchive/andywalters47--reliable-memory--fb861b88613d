module

public import Gacs.Paper.Uniform.LivePorts
public import Gacs.Paper.Uniform.LiveMask
public import Gacs.Paper.Codec.Encode

/-! §19.1. Orders for one product in Example 5.15. A word
occupies w consecutive columns, one bit per column of the
selected lane. Only the listed existing scratch boxes are used.
The left and right operands are read-only. Ticks are logical
pulses, to be separated by quiet ages on the physical schedule. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


abbrev Plane := ℕ → Thread
abbrev Trace := ℕ → Plane
abbrev Job := ℕ → ℕ → Orders

def source (x : Plane) (i : ℕ) (a : Ref) :=
  match a.1 with
  | none => x i a.2
  | some true => x (i+1) a.2
  | some false => x (i-1) a.2

def write (dst : ℕ) (a : Act) := ({} : Orders).act dst a

/-- Bit projection of issued old-source gates. A segment reads
only the physical slots and columns it actually uses. -/
def Plays (w : ℕ) (x : Trace) (t n : ℕ) (f : Job) :=
  ∀ z < n, ∀ i < w, ∀ k < Slot.boxes,
    x (t+z+1) i k = actBit (source (x (t+z)) i) (x (t+z) i k) ((f z i).action k)

variable {x : Trace} {f : Job}

theorem Plays.block {g : Job} (p : Plays w x t n f) (b : u+v ≤ n)
    (eq : ∀ z < v, f (u+z) = g z) : Plays w x (t+u) v g := by
  intro z h i e k q
  have l := p (u+z) (by omega) i e k q
  rw [eq _ h,← Nat.add_assoc] at l
  exact l

theorem Plays.unchanged (p : Plays w x t n f) (a : k < Slot.boxes) (e : i < w)
    (h : ∀ z < n, (f z i).action k = .keep) :
    x (t+n) i k = x t i k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,p n (by omega) i e k a,h _ (by omega),actBit]
    exact ih (fun z u => p z (by omega)) (fun z u => h z (by omega))

theorem written (q : Act) : (write k q).action k = q := by simp [write,Orders.act]

theorem other (q : Act) (h : j ≠ k) : (write k q).action j = .keep := by
  simp [write,Orders.act,h]

def left := 80
def right := 81
def acc := 82
def tmpL := 83
def tmpR := 84
def term := 85
def sum := 86

def send (src dst home tick pos : ℕ) : Act :=
  if tick = 0 ∧ home = pos then .copy (none,src)
  else if pos+tick = home then .copy (some true,dst)
  else if home+tick = pos then .copy (some false,dst)
  else .keep

def flood (src dst home : ℕ) : Job := fun z i => write dst (send src dst home z i)

/-- Reduction modulo X^(2m)+X^m+1, at coordinate i. -/
def atBit (w k i : ℕ) :=
  let m := w/2
  let e := k%(3*m)
  if e < w then decide (i=e) else (decide (i=e-w) ^^ decide (i=e-m))

def mask (w a b i : ℕ) :=
  if atBit w (a+b) i then Act.and (none,tmpL) (none,tmpR) else .fill false

def ticks (w : ℕ) := 2*w+3

def pair (w a b : ℕ) : Job := fun z i =>
  if z < w then flood left tmpL a z i
  else if z < 2*w then flood right tmpR b (z-w) i
  else if z = 2*w then write term (mask w a b i)
  else if z = 2*w+1 then write sum (.xor (none,acc) (none,term))
  else write acc (.copy (none,sum))

def productCost (w : ℕ) := 1 + w*w*ticks w

def product (w : ℕ) : Job := fun z i =>
  if z = 0 then write acc (.fill false)
  else
    let k := (z-1) / ticks w
    pair w (k/w) (k%w) ((z-1)%ticks w) i


end
end Gacs.Paper.Uniform.Live.Parity

