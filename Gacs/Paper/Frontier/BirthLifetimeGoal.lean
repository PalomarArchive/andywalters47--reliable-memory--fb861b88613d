module

public import Gacs.Paper.Frontier.BirthSource

/-! §20.8 → 10.16(d). Use one real creator for both the left limit and occupancy at the moment of birth. This is a witness of a property of the history, never an input to the physical transition. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Newborn
open MeasureTheory Eleven Twelve Thirteen Fourteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
variable {p : Design} {d : ℝ} (j : Stage p d) (e : j.Born)

def sourceAt :=
  (∃ w, LeftArm j e w ∧ survives j e w.1) ∨ fromGerm j.r j.h e.x e.v

/-- The same at a first capture, with the color of the word on the row. -/
def ArmAt (e : j.New) (w : Bool × j.U.S) : Prop :=
  let y := Ten.shift e.x w.1 j.s.next.B
  w.2 ∉ j.U.L.bad ∧ w.2 ∉ j.U.L.latent ∧
    (w.2.2.1.req (!w.1)).on = true ∧
    w.2.2.1.core.val.color = e.read.2.1.core.val.color ∧
    ∃ a, a < e.v ∧ ∀ t, a < t → t < e.v → Twenty.shows j.r j.h y t w.2

def originAt (e : j.New) :=
  (∃ w, ArmAt j e w ∧ standing j.r j.h (Ten.shift e.x w.1 j.s.next.B) e.v) ∨ fromGerm j.r j.h e.x e.v

def Recorded :=
  let o := (readback j e).src
  (∃ b : Bool, let y := Ten.shift e.x b j.s.next.B
               o.input.side (!b) = j.U.L.vacancy.vac ∧
               o.input.side b ∉ j.U.L.latent ∧
               (∃ a, a < e.v ∧ ∀ t, a < t → t < e.v → shows j.r j.h y t (o.input.side b)) ∧
               standing j.r j.h y e.v) ∨
    fromGerm j.r j.h e.x e.v

def RecordedGoal := ∀ {p : Design} {d : ℝ} (j : Stage p d) (e : j.Born),
  sourceAt j e → Recorded j e

end
end Gacs.Paper.Frontier.Newborn


