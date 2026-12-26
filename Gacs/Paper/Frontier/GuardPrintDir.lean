module

public import Gacs.Paper.Frontier.GuardPrintPhysical

@[expose] public section

namespace Gacs.Paper.Frontier.GuardPrint
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending Stage.Ballot WorkBand WorkBand.Cycle
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Control ENNReal Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

/-- The normalized latent record produced by the running machine bears
a live direction stamp even when the result register is overwritten. -/
theorem stamped {s : Level} (i : Ten.Input (Control.S s)) (e : Control.Edit s)
    (x : Control.Decision) (lat : (Control.put (Control.commit i e) x).kind = .latent) :
    (Control.put (Control.commit i e) x).dir = true := by
  rw [Control.put_kind,Control.commit_kind] at lat
  have active : e.kind ≠ .vac := by rw [lat];decide
  have failed : ¬Control.continuing i e := fun p => p.2.2 lat
  rw [Control.put,ite_eq_right (by rw [Control.commit_kind];exact active),
    Control.commit,ite_eq_right active]
  change (if Control.continuing i e then Control.dirStep i
    else if e.kind = .germ then decide (center s ≤ e.core.val.addr.val) else true) = true
  rw [ite_eq_right failed,ite_eq_right (by rw [lat];decide)]

theorem printed {s : Level} {a : Upper.Sizes} {P : Nine.Rules} {F : Nine.Params}
    (i : Ten.Input (Upper.Raw s a)) :
    (Upper.rule a P F i).1 ≠ (idle s.next false).val := by
  rw [Upper.rule_head]
  intro eq
  have h := stamped _ _ _ (congrArg Control.D.kind eq)
  unfold Control.step Control.update at eq
  rw [eq] at h
  exact Bool.false_ne_true h

end
end Gacs.Paper.Frontier.GuardPrint


