module

public import Gacs.Paper.Frontier.DuetSparseGoal
public import Gacs.Paper.Frontier.CallerColumn
public import Gacs.Paper.Frontier.CallerCapture
public import Gacs.Paper.Frontier.CallerSynthesis

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

/-- Transfer an arbitrary encoded late Hold through the actual
member calls. Only unmasked sites must survive. -/
theorem lateWriter : LateWriter := by
  intro g j e b scar init bank trace
  let A := Ribbon.receiver305 g
  obtain ⟨bits,ready⟩ := bank
  have cap := Post.firstCut A j e (Assembly.receiver.room g) init
  refine ⟨bits,?_⟩
  intro f away
  funext k
  let i := Caller.offset j.s f k
  have on : i < j.s.Q := Scalar.inside (s:=j.s) A.scale f k
  obtain ⟨alive,age⟩ := trace f away k
  have after := Caller.deliverHold A j alive age (Caller.young A j cap on) (Scalar.rail j.s f)
  have eq := Caller.link A.frame j.n (Nineteen.block j.s j.L j.h e.x e.u) i on
    (Slot.box Slot.util (Scalar.rail j.s f))
  have done := eq.trans (after.trans (ready f away k))
  have width := Height.width j.s A.scale
  dsimp only [Ribbon.wordAt]
  rw [show RS.width (degree j.s A.degree)*f.val = 54*j.s.P*f.val from congrArg (· * f.val) width]
  by_cases l : f.val < checks j.s
  · rw [ite_eq_left l]
    erw [Scalar.rail,decide_eq_false (not_not.mpr l)] at done
    exact done
  rw [ite_eq_right l]
  erw [Scalar.rail,decide_eq_true l] at done
  exact done

#print axioms lateWriter

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
