module

public import Gacs.Paper.S17.ApertureMirror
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

/-! §17.2. A covered interior face must be watching a real sibling on each side. -/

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

variable (g : StripOn j x r a b) (lo : r.L ≤ k) (hi : k < r.R)
include g lo hi

/-- The ordinary lip continues for two high dwells beyond
the left endpoint of the observed prefix. It need not be the
young member's issuer. -/
def mature (j : Stage p d) (x : ℤ) (r : Rims j.s) (a b : Time) :=
  ∀ n, lip (j:=j) r n → ∃ v, v+2*j.s.high ≤ a ∧
    MemberRun j.A (Seventeen.baseAt j.A x n) v b

/-- The unexposed side really recorded a sibling. A member
with the retained interior address has no end exemption. -/
theorem StripOn.paired_at (start : a ≤ t) (stop : t ≤ b)
    (live : member j.A (Seventeen.baseAt j.A x k) t)
    (quiet : ¬anyExposed (Control.read (j.readControl (Seventeen.baseAt j.A x k) t)))
    (dir : Bool) :
    j.contact (Seventeen.baseAt j.A x k) dir t ∧
      ¬endCell dir (j.A.F (j.h (Seventeen.baseAt j.A x k) t)).toHead := by
  have on := hi.trans_le r.inside
  have ne : ¬endCell dir (j.A.F (j.h (Seventeen.baseAt j.A x k) t)).toHead := by
    have L := g.L
    have R := g.R
    change ¬index (j.A.F (j.A.h (Seventeen.baseAt j.A x k) t)).toHead = _
    rw [index,g.current.aligned _ on t start stop live,
      Int.emod_eq_of_lt (by omega) (by change (k:ℤ) < j.s.Q;omega)]
    change (k:ℤ) ≠ endAddr j.s dir
    cases dir <;> simp only [endAddr,ite_true,Bool.false_eq_true,ite_false] <;> omega
  refine ⟨?_,ne⟩
  have pair : paired (Control.cells (j.readControl (Seventeen.baseAt j.A x k) t)) dir :=
    by_contradiction (fun bad => quiet ⟨dir,(member_exposed (Control.cells (j.readControl (Seventeen.baseAt j.A x k) t)) dir live).mpr ⟨bad,ne⟩⟩)
  exact portal_pair (portal:=j.portal) (A:=j.A) (fun _ => rfl) pair

/-- Each surviving interior pitch has a dated, genuine wake
with a comparison run all the way to the demanded endpoint. -/
theorem StripOn.run (f : funded j.s) (start : a ≤ t) (stop : t ≤ b)
    (live : member j.A (Seventeen.baseAt j.A x k) t) :
    ∃ w, a < w ∧ w ≤ t ∧ j.FreshRun (Seventeen.baseAt j.A x k) w ∧
      MemberRun j.A (Seventeen.baseAt j.A x k) w b := by
  have on := hi.trans_le r.inside
  have test := g.inspect _ on
  obtain ⟨z,w,d,aw,birth⟩ := restoration j.ground (j.protocol f).table test
    (g.young k lo hi) stop live ⟨a,⟨le_rfl,start⟩,g.empty k lo hi⟩
  have wb := birth.ordered.trans stop
  refine ⟨w,aw,birth.ordered,fresh_run f test aw wb birth,j.ground,wb,?_,?_⟩
  · exact fun _ p => g.current.stays k on w aw.le wb
      (birth.held _ ⟨le_rfl,birth.ordered⟩) _ p.1 p.2
  exact fun _ p => test.check (.inl rfl) (aw.le.trans p.1) p.2
end Chain
end Stage

end
end Gacs.Paper.Frontier
