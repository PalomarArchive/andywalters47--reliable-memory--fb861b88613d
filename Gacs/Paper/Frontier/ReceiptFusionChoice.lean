module

public import Gacs.Paper.Frontier.ReceiptFusionSeam
public import Gacs.Paper.Frontier.RecoverEncode
public import Gacs.Paper.Frontier.Assembly

/-! §§11.6, 19.4 and 20.7. One physical symbol can hold every
significant position of the scalar letter, uniformly across levels.
Use this to lift a seam of two physical encodings to a whole letter.
Neither local launch paths nor sync of the two sides follow from this. -/

@[expose] public section

namespace Gacs.Paper.Frontier.ReceiptFusion
open RS RS.Wire Eleven Twelve Gacs.Paper.Uniform Live Live.Access Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 2600000
variable {s : Level} {r l : ℕ}

def compact (s : Level) (r : ℕ) :=
  Desk.stem Access.fixed s + 1 ≤ RS.width (degree s r)

def RoomGoal : Prop :=
  ∀ {p : Plan} (g : Goal) (K : ℕ), 2^19 ≤ K →
    ∀ v : Literal p 128, ∃ h : Assembly.Sized g K v,
      ∀ n, compact ⟨h.layout,n⟩ h.degree

open Ribbon

def join (ok : Scale s.plan r) (a b : Upper.Raw s (Solo s)) (l : ℕ) (x : Ink) :=
  let y := wordAt (checks s) (degree s r) l x
  let left := Ribbon.canonical ok a
  let right := Ribbon.canonical ok b
  (∀ j : Fin (checks s), y (j.castAdd 8) = left (j.castAdd 8) ∨
    y (j.castAdd 8) = right (j.castAdd 8)) ∧
  (differences y left ∩ differences y right).card ≤ 1

def ReadGoal : Prop :=
  ∀ {s : Level} {r l : ℕ} (ok : Scale s.plan r) (room : Room s r),
    compact s r → ∀ (a b : Upper.Raw s (Solo s)) (x : Ink),
    a ∉ (Upper.alphabet s.next (Upper.aux s (Solo s))).bad →
    b ∉ (Upper.alphabet s.next (Upper.aux s (Solo s))).bad →
    join ok a b l x →
    readBand room l x = a ∨ readBand room l x = b

end
end Gacs.Paper.Frontier.ReceiptFusion
