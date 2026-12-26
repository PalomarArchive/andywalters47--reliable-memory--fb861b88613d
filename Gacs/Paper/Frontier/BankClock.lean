module

public import Gacs.Paper.Frontier.CrossingGoal
public import Gacs.Paper.Frontier.ReadDamaged

/-! Reuse the exact pre-existing field reads at the input of the
new two-bank writer. Their declarations precede all encoder semantics. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

namespace Caller.Field
def atPitch (o : ℤ) (t : Time) (i : ℕ) := j.h (Nineteen.place j.s o i) t
def clockAt (o : ℤ) (i : ℕ) (t : Time) := ageAt j (Nineteen.place j.s o i) t

structure Arrived (o : ℤ) (u b : Time) (i n : ℕ) (v : Time) : Prop where
  date : v ∈ Set.Icc u b
  atAge : clockAt a j o i v = n
  rose : ∃ q, u < q ∧ PhysicalRead j.A (Nineteen.place j.s o i) q v ∧
    clockAt a j o i q + 1 = n

def moment (o : ℤ) (u b : Time) (i n : ℕ) :=
  if h : ∃ v, Arrived a j o u b i n v then h.choose else u

def point (o : ℤ) (u b : Time) (i n : ℕ) :=
  atPitch a j o (moment a j o u b i n) i

def pin (k : ℕ) (y : j.L.S) := (bank a.frame j.n y).narrow k

def resultBit (y : j.L.S) := pin a j 8 y ^^ pin a j 110 y

def captured (o : ℤ) (u b : Time) (i : ℕ) :=
  resultBit a j (point a j o u b i j.s.process)

end Caller.Field

namespace WorkBand.Loading.Post
def memory (j : Stage D δ) (o : ℤ) (i : ℕ) (t : Time) :=
  Caller.bank D.toTower j.n (j.h (point j o i) t)

def actual (o : ℤ) (h : Time) :=
  content j.r.tracks (block j.s j.L j.h o h)

def native (o : ℤ) (h : Time) :=
  captures j.r j.h o h ∧
  Ribbon.encoded (p:=a.frame) (n:=j.n) a.scale (block j.s j.L j.h o h) (actual a j o h)

end WorkBand.Loading.Post
end
end Gacs.Paper.Frontier
