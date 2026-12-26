module

public import Bind22.FirstSeat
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

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time} {i k n m N : ℕ} {x y z O : ℤ}
  {r : Rims j.s}
namespace Urgent
variable (q : e.Urgent i v a b)
include q



theorem seed_date (f : funded j.s) {dir : Bool} (on : k < j.s.Q)
    (free : ¬e.scar k) (way : if dir then (k:ℤ)+22 ≤ center j.s else center j.s+22 ≤ (k:ℤ))
    (last : T ≤ v+60000000*j.s.high)
    (born : Restored j.A (Seventeen.baseAt j.A e.y k) dir u w T)
    (date : v+26*j.s.high ≤ w) (own : belonging j.A e.y (Seventeen.baseAt j.A e.y k) w)
    (read : t ∈ Set.Icc w T) :
    let y := Nineteen.place j.s e.y k
    ∃ u' w', Locus.Taken j.A y (v+180*j.s.high) t e.y u' w' dir ∧
      belonging j.A e.y (Gap15.near j.A y dir) u' := by
  let y := Nineteen.place j.s e.y k
  have av := le_self_add.trans (q.land.near.le.trans q.land.drySide.le)
  have au : a ≤ u := by
    apply le_of_add_le_add_right (a:=j.s.high)
    refine (add_le_add av (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 26))).trans (date.trans born.short.le)
  have aw := au.trans born.before.le
  have run : MemberRun j.A y w t :=
    ⟨j.ground,read.1,fun z h => born.held z ⟨h.1,h.2.trans read.2⟩,fun _ h =>
      q.tested on free (aw.trans h.1) (h.2.trans (read.2.trans (last.trans q.room.le)))⟩
  have own' : belonging j.A e.y y t := by
    refine ⟨?_,born.held _ read⟩
    change y - (j.markAt y t).addr.val*j.s.B = e.y
    rw [j.stored f run read.1 le_rfl]
    exact own.1
  rcases q.first_seat f on free way (read.2.trans last) own' with old|⟨o,z,s,take,parent,_⟩
  · have latent : (j.A.F (j.A.h y u)).kind = .latent := (born.born.issued own.2 (j.protocol f).heal).1
    have original : (j.A.F (j.A.h y u)).kind = .member := old _ ⟨au,born.before.le.trans read.1⟩
    cases latent.symm.trans original
  exact ⟨o,z,take,parent⟩
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
