module

public import Gacs.Paper.Gap15.ClockVoteStep

/-! G · §16.4 → §§19–20. Locate the exact lower read and write dates of a Process decision. The input may precede a grid date, since the focal letter then stays fixed. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15

namespace Ballot
variable {j} {i : ℕ} {d : Bool}

def ageAt (j : Stage p e) (x : ℤ) (u : Time) :=
  (j.A.F (j.h x u)).age.val

def bit (j : Stage p e) (x : ℤ) (u : Time) :=
  (j.A.F (j.h x u)).doomed

def result (j : Stage p e) (x : ℤ) (u : Time) :=
  (j.cell (j.h x u)).2.result.doomed

structure Choice (j : Stage p e) (x : ℤ) (u v : Time) (d : Bool) : Prop where
  call : PhysicalRead j.A x u v
  phase : ageAt j x u = j.s.process
  rise : ageAt j x v = j.s.process + 1
  input : result j x u = d
  output : bit j x v = d

/-- An actual changed bit, acquired strictly after the decision.
The donor port and the two read ages stay available for tracing it. -/
structure Transfer (j : Stage p e) (x : ℤ) (u v : Time) (d : Bool) : Prop where
  call : PhysicalRead j.A x u v
  prior : j.s.process < ageAt j x u
  later : j.s.process < ageAt j x v
  phase : Control.steady j.s (ageAt j x u)
  changed : bit j x u ≠ d
  output : bit j x v = d
  backed : ∃ side, Control.grantsBit (j.inputAt x u) Control.doomTrack side ∧
    ((j.inputAt x u).side side).2.core.val.doomed = d

def copied (j : Stage p e) (x : ℤ) (a b : Time) (d : Bool) :=
  ∃ u v, a < u ∧ v ≤ b ∧ Transfer j x u v d

theorem commit (r : MemberRun j.A x a b)
    (safe : ∀ t ∈ Set.Icc a b, ageAt j x t < j.s.U-1)
    (g : PairGrid j.A.h x x a b) (on : i < g.n)
    (change : j.h x (g.date (i+1)) ≠ j.h x (g.date i)) :
    ∃ t, PhysicalRead j.A x t (g.date (i+1)) ∧ j.h x t = j.h x (g.date i) ∧
      bit j x (g.date (i+1)) =
        if ageAt j x t = j.s.process then result j x t else Control.headDoom (j.inputAt x t) := by
  obtain ⟨w,read,eq⟩ := PairGrid.active (A:=j.A) g r on change
  refine ⟨w,read,eq,?_⟩
  have live := r.live _ ⟨(g.point on.le).1,(g.point on.le).2.1⟩
  unfold member at live
  rw [←eq] at live
  have held : ageAt j x w = ageAt j x (g.date i) := by
    unfold ageAt
    change (j.A.F (j.A.h x w)).age.val = (j.A.F (j.A.h x (g.date i))).age.val
    rw [eq]
  have old := held.trans_lt (safe _ ⟨(g.point on.le).1,(g.point on.le).2.1⟩)
  exact latch (j.physical (atTime j.h w) x _ read.called)
    live (r.live _ ⟨(g.point on).1,(g.point on).2.1⟩) old

end Ballot
end Stage

end
end Gacs.Paper.Frontier
