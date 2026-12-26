module

public import Gacs.Paper.Frontier.CallerBallot
public import Gacs.Paper.Gap15.ClockVoteTest

/-! §§19–20 → §16.4. At every level on the installed machine, an actual split on the first ordinary passage must occur in the physical election panels. In particular, two sound rounds per site rule out that branch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {g : Goal} {K : ℕ} {v : Literal p 128} (a : Assembly.Sized g K v)
    {δ : ℝ} (j : Stage a.design δ)
open Stage

def panels : Ballot.Panel j :=
  fun y i => Live.vacant ((bank a.frame j.n y).votes.localBits i)

theorem installed : Ballot.readsFrom j (panels a j) := by
  intro x y act occupied
  split
  · exact doom a j act occupied ‹_›
  · exact congrArg Control.Decision.doomed (preserved a j act occupied ‹_›)

variable {e : j.Pending} {w z t : Time}

theorem actualConflict (f : Gap15.funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (d : e.Record e.v w z) (cost : 3*j.s.high ≤ w) (dis : e.dissentAt w t e.v) :
    Ballot.conflict j (panels a j) e.y (Pending.seedAt j.s w) t :=
  Ballot.first (installed a j) f room d cost dis

theorem cleanAgreement (f : Gap15.funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (d : e.Record e.v w z) (cost : 3*j.s.high ≤ w) (answer : Bool)
    (sound : ∀ k < j.s.Q, Ballot.sound j (panels a j) (Nineteen.place j.s e.y k)
      (Pending.seedAt j.s w) t answer) : ¬ e.dissentAt w t e.v := by
  intro split
  obtain ⟨_,on,wrong⟩ := (actualConflict a j f room d cost split).failure answer
  exact wrong (sound _ on)

end
end Gacs.Paper.Frontier.Caller
