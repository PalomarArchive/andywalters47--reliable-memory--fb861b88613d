module

public import Gacs.Paper.Frontier.RecoverEncode

/-! §19.5. The actual legalize-tally order selects the normalized word on both physical bands. For each emitted bit one bank may differ. The two supporting copies need not be the same for different bits. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
set_option maxRecDepth 2600
variable {s : Level} {r l n d : ℕ} (ok : Scale s.plan r)
   (v : Visit) (time : ℕ)

def applyAt (a : Task) (x : Ink) : Ink :=
   fun i k => actBit (Parity.source x i) (x i k) ((a.assign {}).action k)

theorem tallyOrder (ready : 3*(v.gap+2*v.code) ≤ time) (i : ℕ) (b : Bool) (x : Ink) :
    applyAt (v.legalize l time) x i (Slot.box l b) =
      Live.majority (x i (Slot.box (Slot.check 0) b)) (x i (Slot.box (Slot.check 1) b))
        (x i (Slot.box (Slot.check 2) b)) := by
  have h : 3 ≤ time/(v.gap+2*v.code) := by
    have p : 0 < v.gap := Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) (stages v.s).1)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr ready
  simp only [applyAt,Visit.legalize,ite_eq_left h,tally,assign]
  cases b <;> simp [Orders.majority,Orders.act,Slot.box,Slot.check,actBit,Parity.source]

theorem tallyBit (ready : 3*(v.gap+2*v.code) ≤ time) (x : Ink)
    (g : Fin (n+2*4)) (k : Fin (RS.width d)) :
    wordAt n d l (applyAt (v.legalize l time) x) g k =
      Live.majority (wordAt n d (Slot.check 0) x g k)
        (wordAt n d (Slot.check 1) x g k) (wordAt n d (Slot.check 2) x g k) := by
  unfold wordAt
  split
  · exact tallyOrder v time ready _ false x
  exact tallyOrder v time ready _ true x

theorem voted (f : Fin 3 → Bool) (b : Bool) (except : Fin 3) (h : ∀ a, a ≠ except → f a = b) :
    Live.majority (f 0) (f 1) (f 2) = b := by
  fin_cases except
  · rw [h 1 (by decide),h 2 (by decide)]
    cases b <;> cases f 0 <;> rfl
  · rw [h 0 (by decide),h 2 (by decide)]
    cases b <;> cases f 1 <;> rfl
  rw [h 0 (by decide),h 1 (by decide)]
  cases b <;> cases f 2 <;> rfl

def endorsements (ok : Scale s.plan r) (x : Ink) (z : Upper.Raw s (Solo s)) :=
  ∀ g k, ∃ except : Fin 3, ∀ a : Fin 3, a ≠ except →
    wordAt (checks s) (degree s r) (Slot.check a.val) x g k = canonical ok z g k

theorem selected (ready : 3*(v.gap+2*v.code) ≤ time) (x : Ink) (z : Upper.Raw s (Solo s))
    (held : endorsements ok x z) :
    wordAt (checks s) (degree s r) l (applyAt (v.legalize l time) x) = canonical ok z := by
  funext g k
  rw [tallyBit v time ready]
  obtain ⟨_,h⟩ := held g k
  exact voted (fun a => wordAt _ _ (Slot.check a.val) x g k) _ _ h

end
end Gacs.Paper.Frontier.Ribbon

