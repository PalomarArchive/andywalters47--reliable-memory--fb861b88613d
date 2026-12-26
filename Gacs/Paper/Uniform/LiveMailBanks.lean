module

public import Gacs.Paper.Uniform.LiveMailActions

/-! §§18.1,19.3–4. Projection of the real eight data
messages and both paired receiver banks. Only the chosen
direction's link has an effect on one destination. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail
open Twelve
noncomputable section


def field (pay : Bool) : Field := if pay then .pay else .util

def into (j pay : Bool) := if pay then Slot.received j else Slot.retrieved j

def originSlot (k pay : Bool) := if pay then Slot.display k else Slot.util

def arrivalRef (r : Offer) (pay : Bool) := if pay then r.pay else r.util

def borrowed (r : Option Ref) (h : Bool) : Code :=
  match r with
  | none => idle
  | some a => read a.1 (Slot.box a.2 h)

variable (s : Level) (i : Ten.Input Card)

theorem sentLink (k l pay h : Bool) :
    code (send s .guarded i {}) (Slot.link k l pay) h =
      change (edit s .guarded i k l (field pay)) k (field pay) h idle := by
  simp only [send,List.foldl,changed]
  cases k <;> cases l <;> cases pay <;> rfl

theorem spared (x : ℕ) (h : Bool) (e : x < 32) :
    code (send s .guarded i {}) x h = idle := by
  have d (k l : Bool) (f : Field) : x ≠ track k l f := by
    unfold track Slot.link
    omega
  simp only [send,List.foldl,changed,ite_eq_right (d _ _ _)]
  rfl

variable (age : ℕ) (z : Latch) (offer : Bool → Offer) (o : Orders)

theorem getExcept (j : Bool) (x : ℕ) (h : Bool) (a : x ≠ Slot.retrieved j)
    (b : x ≠ Slot.received j) :
    code (getSide s .guarded age z offer o j) x h = code o x h := by
  simp only [getSide,show (Reading.guarded == Reading.literal) = false by rfl,Bool.false_and,
    Bool.false_eq_true,↓reduceIte]
  split_ifs <;> simp only [cleared_else _ _ _ _ b,cleared_else _ _ _ _ a,
    copied_else _ _ _ _ _ b,copied_else _ _ _ _ _ a]

theorem leftAlone (x : ℕ) (h : Bool) (a : ∀ j, x ≠ Slot.retrieved j) (b : ∀ j, x ≠ Slot.received j) :
    code (getBoth s .guarded age z offer o) x h = code o x h := by
  rw [getBoth,getExcept _ _ _ _ _ _ _ _ (a _) (b _),getExcept _ _ _ _ _ _ _ _ (a _) (b _)]

theorem own (j pay h : Bool) (e : code o (into j pay) h = idle)
    (early : age < s.compute) (run : z.receiving = true)
    (on : stop s .guarded age z = false) :
    code (getSide s .guarded age z offer o j) (into j pay) h =
      borrowed (arrivalRef (offer j) pay) h := by
  simp only [getSide,run,Bool.not_true,Bool.false_or,decide_eq_false (Nat.not_le.mpr early),
    on,Bool.and_false,show (Reading.guarded == Reading.literal) = false by rfl,Bool.false_and,
    Bool.false_eq_true,↓reduceIte]
  cases pay
  · apply copied_at
    rw [copied_else _ _ _ _ _ (show Slot.retrieved j ≠ Slot.received j by cases j <;> decide)]
    exact e
  rw [copied_else _ _ _ _ _ (show into j true ≠ Slot.retrieved j by cases j <;> decide)]
  exact copied_at _ _ _ _ e

theorem getAt (j pay h : Bool) (e : code o (into j pay) h = idle)
    (early : age < s.compute) (run : z.receiving = true)
    (on : stop s .guarded age z = false) :
    code (getBoth s .guarded age z offer o) (into j pay) h =
      borrowed (arrivalRef (offer j) pay) h := by
  rw [getBoth]
  cases j
  · rw [getExcept _ _ _ _ _ _ _ _ (by cases pay <;> decide) (by cases pay <;> decide)]
    exact own _ _ _ _ _ _ _ _ e early run on
  refine own _ _ _ _ _ _ _ _ ?_ early run on
  rw [getExcept _ _ _ _ _ _ _ _ (by cases pay <;> decide) (by cases pay <;> decide)]
  exact e

end
end Gacs.Paper.Uniform.Live.Mail

