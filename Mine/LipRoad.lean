module

public import Mine.LipMeet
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

/-! §17.2. The steps of a ray. A ray runs through neighbouring columns with falling dates. At its date t the
column x shows the output of a call that read x and the next column y at the earlier date v. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Seventeen
open LipCount
open Fourteen hiding potential height
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {s : Level}

/-- The state of x at t was written at b by a call that read at v. -/
structure Seen (j : Stage p d) (x : ℤ) (t v b : Time) : Prop where
  call : Call j x v b
  le : b ≤ t
  same : j.h x t = j.h x b
  rest : ∀ w, b ≤ w → w ≤ t → j.h x w = j.h x b
  short : t < v+2*j.M.P.upper

/-- One step along siblings, of any live kind. -/
structure Linked (j : Stage p d) (x : ℤ) (r : Bool) (t v : Time) : Prop where
  seen : ∃ b, Seen j x t v b
  live : (j.data x t).kind.live
  sib : siblings (spot j x v) (spot j (Gap15.near j.A x r) v) r

/-- One step between two members that need not be siblings: the next column is at most one behind in the
direction k, and at most C ahead. -/
structure Tipped (j : Stage p d) (x : ℤ) (r k : Bool) (C : ℤ) (t v : Time) : Prop where
  seen : ∃ b, Seen j x t v b
  kind : (j.data x t).kind = .member
  pair : Matched (spot j x v) (spot j (Gap15.near j.A x r) v) r
  ahead : Ahead k C (spot j x t) (spot j (Gap15.near j.A x r) v)

/-- The column number carried by a cell: its address modulo Q. -/
def place (z : Cell s) : ℤ := index z.toHead
end
end Gacs.Paper.Frontier.Stage
