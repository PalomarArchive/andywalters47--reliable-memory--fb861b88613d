module

public import Gacs.Paper.S17.RecoveryHit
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
public import Finish.Opening

/-! §17.2 → §20.2. An actual capture, a paid later hit and one protected band produce precisely the urgent incident used for completed pairs. No terminal switch of the upper cell is required. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Gap15
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x : ℤ} {i m k : ℕ} {a b t v u w : Time}

namespace RecoveryWindow
variable (e : j.RecoveryWindow) {r z : Time}

def supported (i : ℕ) (z r : Time) :=
  ∀ t ∈ Set.Icc z (r+60000000*j.s.high), j.StripOn e.y i 100000000 t ∧
    j.beforeEndOn e.y i t

theorem summon (still : Gacs.Paper.Frontier.Shift.back = 0) (f : funded j.s) (first : e.Opening)
    (origin : z+2*j.s.high = e.u) (c : Core j.s i) (hit : e.impact r)
    (room : r+60000000*j.s.high < e.v) (pass : e.supported i z r) :
    ∃ a b, e.Urgent i r a b := by
  have init : z ≤ e.u := le_self_add.trans origin.le
  have cut : e.u < r := hit.1
  have side : r ≤ r+60000000*j.s.high := le_self_add
  have early (w : Time) (h : w ∈ Set.Ico e.u r) : j.belowAtOn e.y i w :=
    (pass w ⟨init.trans h.1,h.2.le.trans side⟩).2.below
  obtain ⟨a,b,q,hi⟩ := e.patch_start f c first
    (t:=r) ⟨cut.le,side.trans room.le⟩ early hit le_self_add
  have az : z ≤ a := le_of_add_le_add_right (origin.le.trans (q.starts.trans q.near.ge))
  refine ⟨a,b,⟨⟨c,hit,q,first,room,?_,e.after_impact hit le_rfl room.le,?_⟩,?_,.inl still,e.unspread_still still _,.inl still⟩⟩
  · exact e.pre_hit f c first hit q (hi.trans (side.trans room.le))
      (fun w h => early _ ⟨h.1,h.2.trans_le hi⟩)
  · intro t h
    have intact := pass t ⟨az.trans h.1,h.2⟩
    exact ⟨intact.1,intact.2.below⟩
  · exact fun t h => (pass _ ⟨init.trans h.1,h.2⟩).2

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
