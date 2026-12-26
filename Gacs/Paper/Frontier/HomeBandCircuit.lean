module

public import Gacs.Paper.Frontier.HomeBandRows

/-! §14.8 fits the existing literal. The previous member branch and
all issued task depths are unchanged. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.HomeBand
open Eleven Twelve Thirteen Template Parity Frontier
open scoped Classical
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
open Access

open Calendar
open Schedule (branch)
variable (m : ℕ) (p : Plan)

theorem circuit : WiringGoal := ⟨fun m p => ⟨Calendar.proc m p⟩,fun _ _ u => ⟨rows u⟩⟩

end
end Gacs.Paper.Uniform.Live.HomeBand
