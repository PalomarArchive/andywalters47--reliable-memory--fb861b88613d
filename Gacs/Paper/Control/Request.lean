module

public import Gacs.Paper.Control.Signals

/-! The two delayed 14.8 calls route Extend and Grow to the receiving side. The paid active wish also addresses weaker live blockers by 14.6. This is the extension caller used in §15.16. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} (i : Input (S s)) (j g : Bool)

def timed :=
  let a := ((front i).side j).age.val
  if g then Gap15.growAt s < a ∧ a ≤ Gap15.stopAt s ∧ ((front i).side j).growing (!j) = true
  else extension s a

scoped instance test_timed : Decidable (timed i j g) := by
  unfold timed
  infer_instance

/-- A live extension in the desired state on the paired
edge is already installed. Priority between rival issuers
does not start another Die against that same sibling. -/
def attached := (i.center.2.kind = Fourteen.ext g (!j) ∧ paired (cells i) j) ∨
  (i.center.2.kind = .growth false ∧ s.U-1 ≤ i.center.2.core.val.age.val+12000*s.Q)

scoped instance attachedTest : Decidable (attached i j g) := by
  unfold attached
  infer_instance

def extRequest :=
  i.center.2.kind ≠ .vac ∧ timed i j g ∧ armLess (front i) j ∧
  ((front i).side j).wish (!j) = Fourteen.ext g (!j) ∧ permit (front i) j ∧ ¬attached i j g

scoped instance test_extRequest : Decidable (extRequest i j g) := by
  unfold extRequest
  infer_instance

def dueExt := extRequest i j g ∧ (i.center.2.growWait j g).val = 1

scoped instance test_dueExt : Decidable (dueExt i j g) := by
  unfold dueExt
  infer_instance

def growTick : Counter Gap15.growDelay :=
  let w := i.center.2.growWait j g
  if dueExt i j g ∧ i.center.2.kind.live then w
  else (waitStep (decide (extRequest i j g)) w).2

def extPressure :=
  i.center.2.kind.live ∧ ∃ j g, dueExt i j g

scoped instance test_extPressure : Decidable (extPressure i) := by
  unfold extPressure
  infer_instance

/-- A due passive claim comes from the age and Growing field of the actual issuing side. -/
theorem authorized (a : dueExt i j g) (q : i.center.2.kind = .latent) :
    Gap15.receiving (front i) (!j) g := by
  refine ⟨q,?_⟩
  rw [Bool.not_not]
  have h := a.1.2.1
  cases g
  · exact h
  · exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩

def nongerm (u : Input (Actor s)) (j : Bool) (k : Kind) :=
  armLess u j ∧ (u.side j).wish (!j) = k ∧
    ((k = .member ∧ (u.side j).kind = .member ∧ directionOK j (u.side j).toCell) ∨
      ∃ g, k = Fourteen.ext g (!j) ∧ Gap15.receiving u (!j) g)

end
end Gacs.Paper.Control
