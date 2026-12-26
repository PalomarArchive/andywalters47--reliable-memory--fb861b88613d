module

public import Gacs.Paper.S17.ApertureContacts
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

/-! §17.2. Rule out a first separation caused by a pending command in the newly healed interval. -/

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

/-- Once unexposed, an interior member cannot become
exposed on a retained prefix. A nonmember posing as a
sibling would force the old member to its last age. -/
theorem StripOn.immune (f : funded j.s) (lips : mature j x r a b)
    (start : a ≤ t) (stop : t ≤ b)
    (live : member j.A (Seventeen.baseAt j.A x k) t)
    (quiet : ¬anyExposed (Control.read (j.readControl (Seventeen.baseAt j.A x k) t)))
    (dir : Bool) :
    paired (Control.cells (j.readControl (Seventeen.baseAt j.A x k) b)) dir := by
  let y := Seventeen.baseAt j.A x k
  obtain ⟨meet,end₀⟩ := g.paired_at lo hi start stop live quiet dir
  obtain ⟨w,aw,wt,grant,run⟩ := g.run lo hi f start stop live
  have wb := wt.trans stop
  have got : ∃ z, z ≤ t ∧ (z+2*j.s.high ≤ w ∨ j.FreshRun (near j.A y dir) z)
      ∧ MemberRun j.A (near j.A y dir) z b := by
    obtain ⟨l,eq,alt⟩ := g.next lo hi dir
    change near j.A y dir = _ at eq
    rw [eq]
    rcases alt with ⟨l',h'⟩|out
    · have m : member j.A (Seventeen.baseAt j.A x l) t := by
        have back : near j.A (Seventeen.baseAt j.A x l) (!dir) = y := by
          rw [←eq,opposite_pitch]
        have ask := at_member (j:= !dir) (g.inspect _ (h'.trans_le r.inside))
          j.ground (j.protocol f).table start stop (g.young l l' h')
        rw [back,Bool.not_not,←eq] at ask
        have m := ask live end₀ meet
        rwa [←eq]
      obtain ⟨z,_,zt,fresh,col⟩ := g.run l' h' f start stop m
      exact ⟨z,zt,.inr fresh,col⟩
    obtain ⟨z,za,col⟩ := lips l out
    exact ⟨z,(le_self_add.trans za).trans start,.inl (za.trans aw.le),col⟩
  obtain ⟨z,zt,old,col⟩ := got
  exact (contact_test (run.live _ ⟨wb,le_rfl⟩) (col.live _ ⟨col.first,le_rfl⟩)
    (run.tests _ ⟨wb,le_rfl⟩)).mpr (grant_lock f run col grant old wt zt stop meet)
end Chain
end Stage

end
end Gacs.Paper.Frontier
