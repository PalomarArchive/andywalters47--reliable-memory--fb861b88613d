module

public import Gacs.Paper.S17.ApertureStrip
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

/-! §17.2. Charge all aperture grants directly from the verified lip history under real observations. -/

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
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

variable {u : Time}
variable (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Rising r v b) (later : v+45490*j.s.high ≤ u)
    (short : j.warmEnd u r ≤ b+100000*j.s.high) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a t)
    (empty : ∀ n, r.L ≤ n → n < r.R →
      ¬member j.A (Seventeen.baseAt j.A e.y n) (purged j.A u))

include f init big shape later short last seen empty

/-- The two old faces already have their warm-up by the
opening. No restrictions on eligibility or ages of granted
members are needed in the initially empty aperture. -/
theorem frame_until (arrived : purged j.A u ≤ t) (finish : t ≤ j.warmEnd u r) :
    Chain.Frame j e.y r (purged j.A u) t := by
  have vu : v ≤ u := le_self_add.trans later
  have watch := watch_attempt q.hit q.room vu last
  have bt : b ≤ purged j.A u := q.land.drySide.le.trans (vu.trans le_self_add)
  have warm := q.land.near.le.trans bt
  have stop := finish.trans (last.trans q.room.le)
  refine ⟨finish.trans (short.trans (add_le_add_left bt _)),fun i g => (watch i g).narrow le_rfl finish,?_,?_,empty,
    fun w d => q.strip_until f init big shape later short last
      (fun i c y e => seen i c y ⟨e.1,e.2.trans d.2⟩) empty ⟨d.1,d.2.trans finish⟩⟩
  · intro l outer z near end₀
    have gap : a+j.s.high ≤ purged j.A u := by
      rw [two_mul] at warm
      exact (add_le_add_right le_self_add _).trans warm
    have az := (lt_of_add_lt_add_right (gap.trans_lt near)).le
    have width : recessed j.s 44 l := by
      have := shape.L
      have := shape.R
      have dis := shape.gap
      have side := outer.2
      unfold recessed
      omega
    exact q.ridge_zero shape.cover outer.1 ⟨az,end₀.trans stop⟩
      (fun n f w e => seen n f w ⟨e.1,e.2.trans end₀⟩) shape.late width
  intro k lit
  exact ⟨a,warm,q.standing shape.cover lit.1
    ⟨le_self_add.trans (warm.trans arrived),stop⟩ seen⟩
omit seen empty in
/-- The full attempt is one of the permitted service prefixes. -/
theorem after_clear (seen₀ : e.planted r a (j.warmEnd u r))
    (empty₀ : ∀ n, r.L ≤ n → n < r.R →
      ¬member j.A (Seventeen.baseAt j.A e.y n) (purged j.A u)) :
    Chain.Frame j e.y r (purged j.A u) (j.warmEnd u r) :=
  q.frame_until f init big shape later short last seen₀ empty₀
    (le_self_add.trans (after_rounds.trans le_self_add)) le_rfl
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
