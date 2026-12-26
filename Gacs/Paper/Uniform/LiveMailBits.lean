module

public import Gacs.Paper.Uniform.LiveMailOnly

/-! §§18.1–19.4. A single bit of the data paired with a mail
stamp. Each field projection is checked separately against the
physical switch. A copy reads the preceding physical call. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t : ℕ}

abbrev Observation := ℤ → ℕ → ℕ → Bool

def occupiedSlot (pay : Bool) (n : ℕ) :=
  ∃ k l, n = Slot.link k l pay ∨ n = originSlot k pay ∨ n = into k pay

namespace occupiedSlot

theorem link (k l pay : Bool) : occupiedSlot pay (Slot.link k l pay) :=
  ⟨k,l,Or.inl rfl⟩

theorem origin (k pay : Bool) : occupiedSlot pay (originSlot k pay) :=
  ⟨k,false,Or.inr (Or.inl rfl)⟩

theorem receipt (j pay : Bool) : occupiedSlot pay (into j pay) :=
  ⟨j,false,Or.inr (Or.inr rfl)⟩

theorem fits {pay : Bool} {n : ℕ} (h : occupiedSlot pay n) (b : Bool) :
    Slot.box n b < Slot.boxes := by
  obtain ⟨k,l,e⟩ := h
  rcases e with rfl|rfl|rfl <;> cases k <;> cases l <;> cases b <;> cases pay <;> decide

theorem stored {pay : Bool} {n : ℕ} (h : occupiedSlot pay n) (b : Bool) :
    Ribbon.stored (Slot.box n b) = true := decide_eq_true (Or.inl (h.fits b))

theorem shared {n : ℕ} (h : occupiedSlot false n) (b : Bool) :
    sharedSlot (Slot.box n b) = true := by
  obtain ⟨k,l,e⟩ := h
  rcases e with rfl|rfl|rfl <;> cases k <;> cases l <;> cases b <;> decide

end occupiedSlot

def fromAddr (a : ℤ) : Option Bool → ℤ
  | none => a
  | some j => a+sign j

def Seed.thinBit (v : Literal p m) (d : Seed s) (b : Bool) : Observation :=
  fun z t n => (d.memo v z t 0).narrow (Slot.box n b)

theorem Seed.thinAt (v : Literal p m) (d : Seed s) (x i : ℤ) (b : Bool) (t n : ℕ) :
    d.thinBit v b (x+i) t n = (d.memo v x t i).narrow (Slot.box n b) := by
  unfold thinBit memo site
  rw [add_zero]


end
end Gacs.Paper.Uniform.Live.Desk.Wave

