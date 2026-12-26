module

public import Gacs.Paper.Time19.PressureRunCost

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section


namespace Pressure
open Control
open Ten (Input)

variable {p : Design} {δ : ℝ} (j : Stage p δ) (c : ℤ)

/-- A germ interval in actual level coordinates, with center at c. -/
def body (i : ℤ) := c + (i-center j.s)*j.s.B

def col (i : ℤ) (t : Time) := j.data (body j c i) t
def atCol (i : ℤ) (t : Time) := sight j (body j c i) t
def off (i : ℤ) (t : Time) (r : Bool) :=
  let d := atCol j c i t
  ¬(d.adjacent r ∧ (d.side r).2.kind = .germ ∧
    (d.side r).2.sprout.addr.val = d.center.2.sprout.addr.val + sign r)

def line {s : Level} (f : Ends s) := Set.Icc (f false).val (f true).val
def letters {s : Level} (f : Ends s) := (report f).val
def delayEnd (n : ℕ) := (n:Time)*(2*j.s.high)

/-- The physical interval alone, no endpoint fields or reports assumed. -/
structure Settled (x : ℤ) (f : Ends j.s) (a b : Time) : Prop where
  cover : coversCenter f
  paid : b ≤ byFinish p.plan j.n + 3*j.s.high
  safe : ∀ i ∈ line f, inner p.plan j.n x (body j c i)
  shape : ∀ i ∈ line f, ∀ t ∈ Set.Icc a b,
    (col j c i t).kind = .germ ∧ (col j c i t).core.val.addr.val = i ∧
      ¬gGrowing (col j c i t).core.val
  boundary : ∀ r, ∀ t ∈ Set.Icc a b, off j c (f r).val t r

def threshold {s : Level} (d : D s) :=
  d.core.val.stageStart.val + (d.core.val.stageEnd.val-d.core.val.stageStart.val)/10

/-- The center crosses the last computation age after the inward sweep
has had time to settle. Its history is allowed to make arbitrary legal
numbers of calls before crossing. -/
structure Swept (x : ℤ) (f : Ends j.s) (a b : Time) (k : ℕ) : Prop extends Settled j c x f a b where
  start : a + delayEnd j (letters f+1) ≤ k
  last : (k:Time) ≤ b
  phase : ∃ gate, (∀ t ∈ Set.Icc a b, threshold (j.data c t) = gate) ∧
    (∀ t ∈ Set.Icc a (a + delayEnd j (letters f+1)), (j.data c t).core.val.age.val+1 < gate) ∧
    gate ≤ (j.data c k).core.val.age.val + 1

def Sweep : Prop :=
  ∀ (p : Design) (δ : ℝ) (j : Stage p δ) c x f a b k,
    LocalInput j.trial p.orbit j.n x j.w → Swept j c x f a b k →
      ∃ u : ℕ, a < u ∧ (u:Time) ≤ b ∧ (j.data c u).kind = .germ ∧
        (j.data c u).core.val.size.val = letters f

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
