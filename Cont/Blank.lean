module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.GuardPrintFilled
public import Gacs.Paper.Frontier.WorkBandActive

/-! contested. A complete colony that has run one clean work period cannot stay
unreadable. Its old contents are arbitrary: no premise says that they decode.
Either every site votes to retire, or the next captured word is occupied. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Frontier Stage Stage.Pending Stage.Ballot WorkBand WorkBand.Cycle
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Control ENNReal Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

variable {g : Goal} (j : Stage (Assembly.receiver.design g) g.val)
  {o : ℤ} {lo hi t : Time} {pivot : ℕ}

/-- The vote is unanimous, whatever the old contents were. -/
theorem retire_or_keep (b : Stretch j o lo hi pivot) :
    Doom.agreed j o hi ∨ j.undoomed o hi := by
  let a := Ribbon.receiver305 g
  have good := machineClean a j (o:=o) (lo:=lo) (hi:=hi)
  have data := actualFeeds a j b
  by_cases gone : (atMachine a j o lo hi).center.2.1.kind = .vac ∨ (j.U.Tr (atMachine a j o lo hi)).1.kind = .vac
  · exact .inl fun _ on => (retire a j b data on).trans
      (decide_eq_true (gone.imp_right (congrArg Control.D.kind (Finish.issuedExact a j good)).trans))
  · exact .inr fun _ on => (retire a j b data on).trans
      (decide_eq_false fun h => gone
        (h.imp_right (congrArg Control.D.kind (Finish.issuedExact a j good)).symm.trans))

/-- If the colony does not retire, the word captured next is occupied. -/
theorem speaks (b : Stretch j o lo hi pivot) (clip : Caller.Clip j o lo hi t pivot)
    (cap : captures j.r j.h o t) :
    j.U.L.present (fromRow j.r j.h o t) := by
  let a := Ribbon.receiver305 g
  let arg := atMachine a j o lo hi
  have good : j.proper arg := machineClean a j (o:=o) (lo:=lo) (hi:=hi)
  have data := actualFeeds a j b
  have alive : (j.U.Tr arg).1.kind ≠ .vac := by
    intro gone
    have on : 0 < j.s.Q := by have := (stages j.s).1; omega
    have yes := (retire a j b data on).trans
      (decide_eq_true (.inr ((congrArg Control.D.kind (Finish.issuedExact a j good)).trans gone)))
    exact Bool.false_ne_true ((clip.okay 0 on).symm.trans yes)
  have kind : (fromRow j.r j.h o t).2.1.kind ≠ .vac := by
    by_cases old : arg.center.2.1.kind = .vac
    · have on : 0 < j.s.Q := by have := (stages j.s).1; omega
      have yes := (retire a j b data on).trans (decide_eq_true (.inl old))
      exact (Bool.false_ne_true ((clip.okay 0 on).symm.trans yes)).elim
    · have eq := (Finish.native a j b data good old alive clip cap).2
      exact fun h => alive ((congrArg (fun y : j.U.S => y.2.1.kind) eq).symm.trans h)
  exact kind

end
end Gacs.Paper.SteadyBirth
