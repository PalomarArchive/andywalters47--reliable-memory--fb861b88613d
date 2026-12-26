module

public import Gacs.Paper.Frontier.CurtainStand

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {k i l r : ℕ} {s : Level} {t v a b u w : Time}

/-- Every dry pass yields a continuous actual member trajectory from
its left margin to the first terminal approach. The exceptions are
chosen once, before specifying the pass or the stored bit. -/
theorem run : Target := by
  intro D δ j e i t r scale room h z
  obtain ⟨scar,covers⟩ := space e scale room h z.core.size
  refine ⟨scar,?_⟩
  intro p away within bit fit a b ua ab bt dry
  obtain ⟨mid,safe⟩ := covers p away within bit fit
  have at' := ((le_self_add.trans ab).trans bt.le)
  have band := fun v d => stand z (Stage.Pending.room_of_width j.s room) mid safe ua ab dry
    (v:=v) d
  obtain ⟨life,free⟩ := Stage.patch_ready (mid.smaller (by decide))
    (safe.sub (by decide) ua z.date.2) at' (fun v d => (band v d).1)
  exact ⟨life,fun v d => (band v ⟨d.1,d.2.le⟩).2 d.2,free⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain

