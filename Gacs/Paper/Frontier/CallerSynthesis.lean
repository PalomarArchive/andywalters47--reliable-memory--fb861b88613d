module

public import Gacs.Paper.Frontier.CallerSample

/-! §§19.1,19.5. The literal on an ordinary full strip generates the whole distributed codeword, including all eight redundant positions. Take the old prepared bits as inputs, without assuming correctness of those bits or supplying any parity value. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
open Stage
open Live.Caller.Last (slot firing valid provides)
variable {o : ℤ} {i : ℕ} {l : Fin 3} {bit : Bool}
namespace Field
variable {start finish : ℕ} {q v d r : Time}
variable (ray : Survey a j o u b m)
open Live.Caller.PulseIO (opening ops)
open Live.Parity.Pulse
variable {f : ℕ → Orders} {k : ℕ}
open Live.Caller.PulseIO (phase)
open Live.Caller.Last (row hasSlot)
variable {z₀ : ℕ}
variable (awake : ¬wipe a j o u b)
open RS

def history (o : ℤ) (u b : Time) (l : Fin 3) : Trace :=
  fun z => snap a j o u b (Live.Caller.PulseIO.moment j.s l z)

def original (o : ℤ) (u b : Time) (l : Fin 3) (g : Fin (Height.checks j.s))
    (k : Scalar.Bits j.s a.degree) :=
  history a j o u b l 0 (Scalar.index j.s g.val k.val) Header.prepared

def encoded (s : Level) {r : ℕ} (ok : Height.Scale s.plan r)
    (x : Fin (Height.checks s) → Scalar.Bits s r → Bool) :=
  (RS.binaryCode (n:=Height.checks s) (t:=4) (Height.degree s r) (Height.header_room s ok)).encode x

def settled (s : Level) (l : Fin 3) :=
  Live.Caller.PulseIO.moment s l (Live.Caller.Last.row s l).duration

include ray awake
theorem plays (l : Fin 3) :
    (Live.Caller.Last.row j.s l).Phase (Live.low (Slot.vote l.val)) (history a j o u b l) 0 := by
  intro z h i k x _
  have e : Live.Caller.PulseIO.moment j.s l (z+1) =
      Live.Caller.PulseIO.moment j.s l z + 3 := by
    unfold Live.Caller.PulseIO.moment;omega
  rw [zero_add,history,e]
  exact act a j ray (beat a j ray awake z h) k

theorem generated (l : Fin 3) (y : Scalar.Symbols j.s) (k : Scalar.Bits j.s a.degree) :
    let i := Scalar.index j.s y.val k.val
    snap a j o u b (settled j.s l) i (slot l (Scalar.rail j.s y)) =
      encoded j.s a.scale (original a j o u b l) y k := by
  intro i
  let X : Layout.Pass 1 := fun _ => history a j o u b l
  let L := Header.identity (Height.checks j.s) 1
  have charge := Header.payable j.s a.scale (show Slot.vote l.val < 40 by have := hasSlot l;omega)
  have value := Header.encoded (X:=X) (t:=0) charge (fun _ => plays a j ray awake l)
  have row := congrArg (fun Y => Stripes.lane L Y 0) value
  let M := Header.raw (Height.checks j.s) (Height.degree j.s a.degree) (54*j.s.P) 0 X
  change Stripes.lane L _ 0 = Stripes.lane L (Stripes.encode _ L _ M) 0 at row
  rw [Stripes.encode,Stripes.lane_parallel] at row
  have bits : Stripes.split M 0 = original a j o u b l := by
    funext g k
    rw [Stripes.split]
    unfold M Header.raw
    rw [Stripes.stripe_bundle]
    rfl
  rw [bits] at row
  have out := congrFun (congrFun row y) k
  rw [Stripes.lane,Header.read,Stripes.stripe_bundle,zero_add,show L 0 y = y from rfl] at out
  by_cases info : y.val < Height.checks j.s
  · rw [Scalar.rail,decide_eq_false (not_not.mpr info)]
    rw [ite_eq_left info] at out
    exact out
  rw [Scalar.rail,decide_eq_true info]
  rw [ite_eq_right info] at out
  exact out

end Field

end
end Gacs.Paper.Frontier.Caller

