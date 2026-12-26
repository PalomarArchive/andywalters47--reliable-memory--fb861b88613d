module

public import Gacs.Paper.Uniform.LiveRandomWire
public import Gacs.Paper.Uniform.LiveWaveCover
public import Gacs.Paper.Uniform.LiveVoteArrival

/-! §19.7. One sample call at address zero precedes a
funded common interval for the right-moving random bit.
The dates include the real column skew and full local age. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}

namespace Draw


def length (p : Plan) (s : Level) := (p.setup+42)*s.Q
def pulse (p : Plan) (s : Level) :=
  Wave.origin s 2 + (3*Eval.unit s+1+length p s)
def beginAge (p : Plan) (s : Level) := pulse p s + 1
def endAge (p : Plan) (s : Level) := beginAge p s + length p s

def first (p : Plan) (s : Level) := date s 0 (pulse p s)+2
def together (p : Plan) (s : Level) := 132 * beginAge p s + 65*s.Q
def through (p : Plan) (s : Level) := together p s + s.Q

def Budget (p : Plan) (s : Level) :=
  2 + 2 * length p s + 2*s.Q ≤ Eval.unit s

theorem funded (b : Funded v (task y)) : Budget p s.next := b.quarter.2

theorem len (p : Plan) (s : Level) : s.Q ≤ length p s :=
  Nat.le_mul_of_pos_left s.Q (by omega)

theorem tailRoom (e : Budget p s) :
    endAge p s + 2*s.Q ≤ Wave.origin s 2 + Eval.span s := by
  have k : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit;omega
  unfold Budget at e; unfold endAge beginAge pulse; omega

theorem before (e : Budget p s) : through p s < 132*s.process := by
  have h := tailRoom e
  have k := (Wave.room s 2).1
  have q := (stages s).1
  unfold endAge at h
  unfold through together
  omega

theorem middle (a : Wave.inside s i) (lo : together p s ≤ t) (hi : t < through p s) :
    beginAge p s ≤ Wave.count s i t ∧ Wave.count s i t < endAge p s := by
  have h := len p s
  have k := sides s i a
  unfold through together at hi;unfold together at lo
  unfold endAge Wave.count;omega

theorem lasts (e : Budget p s) (i : ℤ) :
    through p s < entry s i := by
  rw [entry_date]
  have := before e
  unfold date;omega

theorem stage (e : Budget p s) (l : Wave.origin s 2 ≤ Wave.count s i t)
    (u : Wave.count s i t < endAge p s) :
    let c := clock s (Wave.count s i t)
    c.computing = true ∧ c.round = 2 ∧ c.tick = Wave.count s i t-Wave.origin s 2 ∧
    c.unit = Eval.unit s := by
  have w := active s i 2 l (by have := tailRoom e;omega)
  exact ⟨decide_eq_true ⟨w.1,w.2.1⟩,w.2.2.2,w.2.2.1,rfl⟩

end Draw

end
end Gacs.Paper.Uniform.Live.Systematic
