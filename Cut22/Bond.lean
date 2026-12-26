module

public import Gacs.Paper.S17.Relight.Lasting
public import Gacs.Paper.S17.ApertureFresh
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! Links between live partners end only with a partner. A watched window opens at w. Each partner is
either present since w or was started inside the window by a real grant. -/

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {dir : Bool} {w a a' u b : Time}

/-- A member column inside the window with a known beginning. -/
structure Since (j : Stage p d) (w : Time) (x : ℤ) (a b : Time) : Prop where
  run : MemberRun j.A x a b
  start : a = w ∨ (w ≤ a ∧ j.FreshRun x a)

theorem Since.after (r : Since j w x a b) : w ≤ a := r.start.elim (fun h => h.ge) And.left

/-- The younger partner is on the given side. -/
theorem younger (f : funded j.s) (old : Since j w x a b)
    (young : Since j w (near j.A x dir) a' b) (order : a ≤ a')
    (late : w+43*j.M.P.upper ≤ u) (ub : u ≤ b) (au : a' ≤ u)
    (hit : j.contact x dir u) : j.contact x dir b := by
  rcases le_or_gt (a'+41*j.M.P.upper) u with mature|soon
  · exact Lasting.permanent f (old.run.during order young.run.first le_rfl) young.run mature ub hit
  have far : w+2*j.M.P.upper < a' := by
    simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_add,NNReal.coe_mul,
      NNReal.coe_ofNat] at late soon ⊢
    linarith
  have fresh : j.FreshRun (near j.A x dir) a' :=
    (young.start.resolve_left (fun h => (le_self_add.trans_lt far).ne' h)).2
  refine fresh_lock f old.run young.run order ?_ fresh ⟨au,ub⟩ hit
  exact old.start.imp (fun h => (congrArg (· + 2*j.M.P.upper) h).trans_le far.le) And.right

/-- Contact at any date after the first 43 upper dwells of the window lasts while both partners do. -/
theorem link_lasts (f : funded j.s) (left : Since j w x a b)
    (right : Since j w (near j.A x dir) a' b)
    (late : w+43*j.M.P.upper ≤ u) (ub : u ≤ b) (au : a ≤ u) (au' : a' ≤ u)
    (hit : j.contact x dir u) : j.contact x dir b := by
  rcases le_total a a' with h|h
  · exact younger f left right h late ub au' hit
  have left' : Since j w (near j.A (near j.A x dir) (!dir)) a b := by rwa [opposite_pitch]
  exact opposite_contact.mp (younger f right left' h late ub au (opposite_contact.mpr hit))

end
end Gacs.Paper.Contested
