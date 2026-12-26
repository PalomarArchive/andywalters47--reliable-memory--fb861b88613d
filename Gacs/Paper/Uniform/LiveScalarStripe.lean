module

public import Gacs.Paper.Uniform.LiveScalarSources

/-! §§19.1–11. Read just the actual scalar bit-plane from each physical candidate. This proves every systematic and check coordinate from the program, including padded positions. At the end of an encode pass the vote bank holds the code word of the gated draw (`encoded`); the code word of the expected header (`response`) is reached only after the sums are installed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

open RS
abbrev Bits (s : Level) (r : ℕ) := Fin (RS.width (Height.degree s r))
abbrev Symbols (s : Level) := Fin (Height.checks s+2*4)
def index (s : Level) (g k : ℕ) := 54*s.P*g+k
def rail (s : Level) (g : Symbols s) := decide (¬ g.val < Height.checks s)

theorem inside (ok : Height.Scale s.plan r) (g : Symbols s) (k : Bits s r) :
    index s g.val k.val < s.Q := by
  have a : k.val < 54*s.P := k.isLt.trans_eq (Height.width s ok)
  have b := Nat.mul_le_mul_right (54*s.P) g.isLt
  rw [Nat.succ_mul,Nat.mul_comm g.val] at b
  have f : (Height.checks s+2*4)*(54*s.P) ≤ s.Q := Height.header s ok
  unfold index
  omega

def bits (v : Literal p m) (d : Seed s) (x : ℤ) (y : Wave.Triple s) (r : ℕ)
    (g : Fin (Height.checks s.next)) (k : Bits s.next r) :=
  Upper.readBit (Draw.expected v d x y) (index s.next g.val k.val)

def response (v : Literal p m) (d : Seed s) (x : ℤ) (y : Wave.Triple s)
    (ok : Height.Scale s.plan r) :=
  (RS.binaryCode (n:=Height.checks s.next) (t:=4) (Height.degree s.next r) (Height.header_room s.next ok)).encode (bits v d x y r)

/-- The gated draw on the header columns: the coin at the stem address, zero elsewhere. -/
def drawBits (p : Plan) (d : Seed s) (x : ℤ) (r : ℕ)
    (g : Fin (Height.checks s.next)) (k : Bits s.next r) :=
  Upper.readBit (Proc.drawn p d x) (index s.next g.val k.val)

/-- The code word of the gated draw. Each encode pass prints it in its vote bank. -/
def drawWord (p : Plan) (d : Seed s) (x : ℤ) (ok : Height.Scale s.plan r) :=
  (RS.binaryCode (n:=Height.checks s.next) (t:=4) (Height.degree s.next r) (Height.header_room s.next ok)).encode (drawBits p d x r)

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
include h reads md setup
variable (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
include cap ok codec

theorem scalarArgs (l : Fin 3) :
    Stripes.split (BusRun.original v d x r (begun p s l) resultSlot) (Fin.last (Seed.width s)) =
      drawBits p d x r := by
  funext g k
  rw [Stripes.split,BusRun.original,Stripes.stripe_bundle]
  exact sourceBit h reads md setup cap ok codec l _

theorem encoded (l : Fin 3) (g : Symbols s.next) (k : Bits s.next r) :
    let a := index s.next g.val k.val
    registers v d x (date s.next a (stageAt s p (l.val+1))) a
      (Slot.box (Slot.vote l.val) (rail s.next g)) = drawWord p d x ok g k := by
  intro a
  let b := Fin.last (Seed.width s)
  have e := BusRun.candidate h reads md setup cap ok codec l
  let c := Height.checks s.next
  let L := Header.identity c (Seed.width s+1)
  have q := congrArg (fun B => Stripes.lane L B b) e
  change Stripes.lane L (paidAt s.next r (begun p s l) (Slot.vote l.val)
      (BusRun.parallel v d x)) b =
    Stripes.lane L (Stripes.encode _ L _
      (BusRun.original v d x r (begun p s l) resultSlot)) b at q
  rw [Stripes.encode,Stripes.lane_parallel] at q
  have a₀ := scalarArgs h reads md setup cap ok codec l
  change Stripes.split _ b = _ at a₀
  rw [a₀] at q
  have val := congrFun (congrFun q g) k
  rw [Stripes.lane,BusRun.paidAt,Header.read,Stripes.stripe_bundle,Pulse.atAge,closes setup] at val
  unfold b at val
  rw [scalar_bit] at val
  change registers v d x (date s.next a (stageAt s p (l.val+1))) a
    (if g.val < Height.checks s.next then Live.low _ else Live.high _) = _ at val
  by_cases l₀ : g.val < Height.checks s.next
  · rw [rail,decide_eq_false (not_not.mpr l₀)]
    rw [ite_eq_left l₀] at val
    exact val
  rw [rail,decide_eq_true l₀]
  rw [ite_eq_right l₀] at val
  exact val


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

