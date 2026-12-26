module

public import Gacs.Paper.S17.FinalSweep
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

/-! §17.2. At the end of service, separate a physical disputed pair from every paid edge. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}


/-- Fields known from the paid births and the clock test
if two components still have not met. Every other edge in
the colony, not just every crossed edge, is already joined. -/
structure Divided (j : Stage p d) (x : ℤ) (r : Rims j.s) (a t b : Time) (k : ℕ) : Prop where
  left : r.L ≤ k+1
  right : k < r.R
  space : k+1 < j.s.Q
  width : a+2772*j.s.high = t
  stop : t ≤ b
  row : ∀ w ∈ Set.Icc a b, ∀ n < j.s.Q,
    member j.A (Seventeen.baseAt j.A x n) w ∧
      (j.A.F (j.h (Seventeen.baseAt j.A x n) w)).addr.val = n
  linked : ∀ w ∈ Set.Icc a b, ∀ n, n+1 < j.s.Q → n ≠ k → joint j.A x w n
  split : ∀ w ∈ Set.Icc a t, ¬joint j.A x w k

/-- The occupied row supplies the exact hypothesis of
the component lemma at the last service deadline, without
the later synchronization reserve. -/
theorem StripOn.full (g : StripOn j x r a b)
    (f : funded j.s)
    (front : Crossing j.A j.issuer j.portal x r a b) :
    Filled j.A x r a (rounds j.A a r.length) := by
  refine ⟨j.ground,le_self_add,g.empty,fun i h =>
    (front.placed j.fills j.writesFace (j.protocol f) le_rfl front.duration i h).1,
    ?_,?_,?_⟩
  · exact fun n _ hi => (g.inspect n (hi.trans_le r.inside)).narrow le_rfl front.duration
  · exact fun n lo hi w start stop => g.young n lo hi w start (stop.trans front.duration)
  exact fun n h w l u => g.current.aligned n h w l (u.trans front.duration)
end Chain
end Stage

end
end Gacs.Paper.Frontier
