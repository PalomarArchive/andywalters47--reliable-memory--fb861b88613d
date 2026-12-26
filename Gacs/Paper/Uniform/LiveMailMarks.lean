module

public import Gacs.Paper.Uniform.LivePost

/-! §18.1. Reflect the unrolled track for the other
direction. The sender and receiver have the same address
in this frame. Crossing changes only the adjacency stamp. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail
open Twelve
noncomputable section

abbrev Data := ℤ → ℕ × Bool

def place (s : Level) (k : Bool) (j : ℤ) : ℤ :=
  if k then j else (s.Q:ℤ)-1-j

def mark (s : Level) (k l : Bool) (f : Data) (j : ℤ) : Stamp :=
  let a := (place s k j).toNat
  ⟨a,a,(f j).1,(f j).2,l⟩

def within (s : Level) (j : ℤ) := 0 ≤ j ∧ j < s.Q

variable {s : Level} {k b : Bool} {i j : ℤ}

theorem onto (s : Level) (k : Bool) {i : ℤ} (h : within s i) : within s (place s k i) := by
  unfold within at *
  cases k <;> simp only [place,Bool.false_eq_true,↓reduceIte] <;> omega

theorem unique (s : Level) (k : Bool) (i j : ℤ) :
    place s k i = place s k j ↔ i = j := by
  cases k <;> simp only [place,Bool.false_eq_true,↓reduceIte]; omega

theorem sweep (s : Level) (k : Bool) (i : ℤ) :
    place s k (i+1) = place s k i + dir k := by
  cases k <;> simp only [place,dir,Bool.false_eq_true,↓reduceIte]; omega

theorem leading (s : Level) (k : Bool) (i : ℤ) :
    place s k i = endAddr s k ↔ i = (s.Q:ℤ)-1 := by
  cases k <;> simp only [place,endAddr,Bool.false_eq_true,↓reduceIte]; omega

theorem trailing (s : Level) (k : Bool) (i : ℤ) :
    place s k i = endAddr s (!k) ↔ i = 0 := by
  cases k <;> simp only [place,endAddr,Bool.false_eq_true,Bool.not_true,Bool.not_false,↓reduceIte]; omega

theorem origin (k l : Bool) (f : Data) (a : within s i) :
    ((mark s k l f i).origin:ℤ) = place s k i :=
  Int.toNat_of_nonneg (onto s k a).1

theorem target (k l : Bool) (f : Data) (a : within s i) :
    ((mark s k l f i).target:ℤ) = place s k i :=
  origin k l f a

theorem identical (m : Stamp) : (some m == some m) = true := by
  change instBEqStamp.beq m m = _
  cases m
  simp [instBEqStamp.beq]

theorem distinct (k l r : Bool) (f g : Data) (a : within s i) (c : within s j) (h : i ≠ j) :
    (some (mark s k l f i) == some (mark s k r g j)) = false := by
  have d : (mark s k l f i).origin ≠ (mark s k r g j).origin := by
    intro e
    have z := congrArg Int.ofNat e
    change ((mark s k l f i).origin:ℤ) = ((mark s k r g j).origin:ℤ) at z
    rw [origin _ _ _ a,origin _ _ _ c] at z
    exact h ((unique _ _ _ _).mp z)
  simp only [mark] at d
  change instBEqStamp.beq (mark s k l f i) (mark s k r g j) = false
  simp [mark,instBEqStamp.beq,d]

theorem compare (k l r : Bool) (f g : Data) (a : within s i) (c : within s j)
    (h : i ≤ j ∧ j ≤ i+1) :
    ordered k (some (mark s k l f i)) (some (mark s k r g j)) = true ∧
    ordered (!k) (some (mark s k r g j)) (some (mark s k l f i)) = true := by
  unfold within at *
  cases k <;> simp [ordered,near,mark,place] <;> omega

theorem goes (m : Face) (f : Data) (h : m.addr = place s k i) (a : within s j) (r : Bool) :
    before .guarded m k true (some (mark s k true f j)) r = decide (i ≤ j) := by
  unfold before
  simp only [show (Reading.guarded == Reading.literal) = false by rfl,Bool.false_eq_true,
    ↓reduceIte,Bool.not_true,Bool.false_or,h,target _ _ _ a]
  cases k <;> simp [dir,place]

end
end Gacs.Paper.Uniform.Live.Mail

