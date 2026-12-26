module

public import Loss21.Window

/-! The installed New supplies the wider test at its own anchor.
The existing caller needs no further hypothesis for the classification. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open scoped Classical
noncomputable section

theorem installed_window (g : Goal) (j : MachineStage g) (init : j.startBirth) (e : j.New) :
    LossWindow j e := loss_window g j init e e.wideAt

theorem restore_band : LossRest → BandRest := by
  intro rest g j init seen e ord dry renewed fresh spent noEarly exclusion
  exact rest g j init seen e ord dry renewed fresh spent noEarly exclusion
    (installed_window g j init e)

theorem loss_result : LossGoal := ⟨loss_window,restore_band⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
