module

public import Gacs.Paper.Time19.PressureStage

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)

variable {s : Level} {i : Input (Control.S s)} {d : D s} {r : Bool}

def supportedMarks (i : Input (Control.S s)) :=
  ∀ r, i.adjacent r = true → (i.side r).2.kind = .germ →
    (i.side r).2.core.val.addr.val = i.center.2.core.val.addr.val + sign r → marked (i.side r).2

theorem mapped (prior : marked i.center.2) (sides : supportedMarks i) :
    (endsStep i false).val ≤ i.center.2.core.val.addr.val ∧
    i.center.2.core.val.addr.val ≤ (endsStep i true).val := by
  constructor
  · unfold endsStep
    dsimp only
    split
    · rename_i h
      have e : (i.side false).2.core.val.addr.val =
          i.center.2.core.val.addr.val + (-1) := h.2.2.2
      have p := (sides false h.2.1 h.2.2.1 h.2.2.2).1
      omega
    exact prior.1
  unfold endsStep
  dsimp only
  split
  · rename_i h
    have e : (i.side true).2.core.val.addr.val = i.center.2.core.val.addr.val + 1 := h.2.2.2
    have p := (sides true h.2.1 h.2.2.1 h.2.2.2).2
    omega
  exact prior.2

theorem properStep (step : Follows i d) (old : i.center.2.kind = .germ) (on : d.kind = .germ)
    (h : proper i.center.2) (sides : supportedMarks i) : proper d := by
  refine complete.mpr ⟨followSpan step old on h,?_⟩
  rw [marked,(readout step old on).1,(captured step old on).1]
  exact mapped (complete.mp h).2 sides
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
