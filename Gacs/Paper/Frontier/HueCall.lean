module

public import Gacs.Paper.Frontier.HueFirst
public import Gacs.Paper.Control.Wake
public import Gacs.Paper.Control.Survivor

/-! §21.4. One call: a cell takes a new colour only from an adjacent live side
when it wakes, and from an issuing neighbour when it is born. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control

variable {s : Level} {i : Ten.Input (Control.S s)}

/-- A waking cell keeps its colour or copies the one of an adjacent live side. -/
theorem wake_hue {e : Edit s} (w : Wake i e) (on : e.kind ≠ .vac) :
    e.core.val.color = i.center.2.core.val.color ∨
      ∃ j, i.adjacent j = true ∧ e.core.val.color = (i.side j).2.core.val.color := by
  cases w with
  | start => exact .inl rfl
  | hold => exact .inl rfl
  | gone => exact (on rfl).elim
  | member j q a _ => exact .inr ⟨j,a,rfl⟩
  | expand j k x _ _ a _ _ => exact .inr ⟨j,a,rfl⟩

/-- A newborn has the colour of a side whose request to it is up. With no such
request it keeps the colour written on the vacancy. -/
theorem birth_hue :
    birthColor i = i.center.2.core.val.color ∨
      ∃ j, ((i.side j).2.req (!j)).on = true ∧
        birthColor i = (i.side j).2.core.val.color := by
  unfold birthColor
  split
  · rename_i h; exact .inr ⟨false,h,rfl⟩
  split
  · rename_i h; exact .inr ⟨true,h,rfl⟩
  exact .inl rfl

#print axioms wake_hue
#print axioms birth_hue
end
end Gacs.Paper.Frontier.Cradle.Splice
