module

public import Gacs.Paper.Control.Maintain

/-! §§12.9,13.1–2,20.4. Identify the executable counter and chosen bit with the donor reading of 13.2. The field can change only by a supported local transfer. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level}

variable (i : Input (S s)) (pick : D s → Track Bool)

theorem count_eq (r : Bool) :
    fieldCount i pick r =
      watchField (pick i.center.2) (fun j => pick (i.side j).2) (fieldPort i) r := by
  unfold fieldCount watchField watch
  dsimp only
  split_ifs <;> rfl

theorem field_eq (ready : Prop) [Decidable ready] :
    (⟨if ready then fieldBit i pick else (pick i.center.2).field,
      fieldCount i pick⟩ : Track Bool) =
    maintain (pick i.center.2) (fun j => pick (i.side j).2) (fieldPort i) ready := by
  have h : fieldCount i pick =
      watchField (pick i.center.2) (fun j => pick (i.side j).2) (fieldPort i) := funext (count_eq _ _)
  rw [h]
  unfold fieldBit maintain Thirteen.request grantsBit
  dsimp only
  split_ifs <;> first | rfl | tauto

theorem doom_track :
    (⟨keepDoom i,fieldCount i doomTrack⟩ : Track Bool) =
    maintain (doomTrack i.center.2) (fun j => doomTrack (i.side j).2)
      (fieldPort i) (doomPhase s (cells i).center.age.val) :=
  field_eq _ _ _

/-- A growth bit comes from the local field or an authorized member port. -/
theorem grow_track (r : Bool) :
    keepGrow i r = i.center.2.core.val.growing r ∨
    ∃ side, fieldPort i side ∧ Lantern.admits i (some r) side ∧
      keepGrow i r = (i.side side).2.core.val.growing r := by
  unfold keepGrow Lantern.physical
  split
  · split
    · rename_i h; exact .inr ⟨false,h.1,h,rfl⟩
    split
    · rename_i h; exact .inr ⟨true,h.1,h,rfl⟩
    exact .inl rfl
  exact .inl rfl

theorem same_neighbors (v : Bool) (old : (cells i).center.doomed = v)
    (good : ∀ j, fieldPort i j → ((cells i).side j).doomed = v) :
    keepDoom i = v := by
  have h := Thirteen.copied (doomTrack i.center.2) (fun j => doomTrack (i.side j).2)
    (fieldPort i) (doomPhase s (cells i).center.age.val) v old
    (fun _ g => good _ g.2.1)
  rw [←doom_track] at h
  exact h

end
end Gacs.Paper.Control
