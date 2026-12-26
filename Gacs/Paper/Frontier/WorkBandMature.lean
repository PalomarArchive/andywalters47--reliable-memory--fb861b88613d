module

public import Gacs.Paper.Frontier.WorkBandMaintained

/-! §20.4. At an actual transfer past Process, the immediate donor is itself past Process. Use the printed steady-age collar and the true read, without imposing a common vote date. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Decision
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)


open Live.Caller.Ballots
variable {arg : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)

open Control


/-- Induction predicate on a single physical row. It imposes no
requirement on cells still about to cast their Process vote. -/
def committed {D : Design} {δ : ℝ} (j : Stage D δ) (o : ℤ)
    (z : Control.Decision) (c : Config ℤ j.L.S) :=
  ∀ i < j.s.Q, j.s.process < (j.A.F (c (Nineteen.place j.s o i))).age.val →
    markedAs z (j.cell (c (Nineteen.place j.s o i))).2

theorem mature {D : Design} {δ : ℝ} (j : Stage D δ) {z : Control.Decision}
    (on : i < j.s.Q) (row : Nineteen.members j.r j.h o u)
    (guarded : guard j.M j.h (Nineteen.place j.s o i) u true)
    (last : j.s.process ≤ Ballot.ageAt j (Nineteen.place j.s o i) u)
    (old : committed j o z (atTime j.h u))
    (p : Control.steady j.s (Ballot.ageAt j (Nineteen.place j.s o i) u))
    (side : Bool) (ok : fieldPort (j.inputAt (Nineteen.place j.s o i) u) side) :
    markedAs z (((j.inputAt (Nineteen.place j.s o i) u).side side).2) := by
  obtain ⟨k,loc,near,contact⟩ := j.field_neighbor on row.cohort guarded side ok
  have edge : i+1=k ∨ k+1=i := by split at near <;> tauto
  have dist := pitch_distance (s:=j.s) (n:=1) row.2.1 loc i on (by omega) (by omega)
  change Ballot.ageAt j (Nineteen.place j.s o i) u ≤
    Ballot.ageAt j (Nineteen.place j.s o k) u + 1 at dist
  unfold Control.steady delta at p
  rw [contact]
  exact old k loc (show j.s.process < Ballot.ageAt j (Nineteen.place j.s o k) u by omega)

end Decision

end
end Gacs.Paper.Frontier.WorkBand
