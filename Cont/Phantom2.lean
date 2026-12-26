module

public import Cont.Phantom

/-! **The end of a row which the upper level cannot see.** After one clean work period a settled low row has retired, or it is
captured again with an accepted word which decodes to a present letter. No `Stage.Task`, no assumption on the old word.
The printing lemmas of the library for a kept letter (`Finish.native`) need a present old centre. For a vacant old centre
(a phantom row: word not accepted, or decoded to the vacancy) the machine gives the Wipe order, and the row prints the blank
word, which the decoder reads as the latent birth letter of false colour (`Caller.Field.zeroRaw`). Both cases give a present
letter (`speaks` in `Blank`). The letter of the second case is NOT the issued letter in general. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Frontier Stage Stage.Pending Stage.Ballot Stage.Doom WorkBand WorkBand.Cycle
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Control ENNReal Template.Eval
noncomputable section

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo hi c t v q T : Time} {pivot : ℕ}

/-- The proposal of the base z is not hidden at v: no mark of big damage, no conflicting proposal of a base nearby.
An assumption on the surroundings, not on the row. It is what `standing` asks besides a present captured word. -/
def Visible (j : Stage (Assembly.receiver.design g) g.val) (z : ℤ) (v : Time) : Prop :=
  ¬marked j.s j.L j.h z v ∧ unobstructed j.r j.h z v

theorem lookback_pos (s : Level) : 0 < (Nineteen.lookback s:Time) := by
  have := (stages s).1
  have := (scales_pos s.plan.large s.n).2.2
  unfold Nineteen.lookback
  positivity

/-- A capture with a present word is a standing row, unless it is hidden. -/
theorem stands (cap : captures j.r j.h z v) (on : j.U.L.present (fromRow j.r j.h z v)) (vis : Visible g j z v) :
    standing j.r j.h z v :=
  ⟨_,vis.1,vis.2,v,⟨le_rfl,lt_add_of_pos_right _ (lookback_pos j.s),cap.1,fun _ h k => (h.not_ge k).elim⟩,on,rfl⟩

end
end Gacs.Paper.SteadyBirth
