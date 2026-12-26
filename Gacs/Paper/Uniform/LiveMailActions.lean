module

public import Gacs.Paper.Uniform.LiveSwitch

/-! §18.1. Old physical source of one low or high band.
A descriptor records its inter-site movement separately
from local writes, just as in the §19.8 order. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail
open Twelve
noncomputable section


abbrev Code := Option (Bool × ℕ) × Act

def code (o : Orders) (m : ℕ) (h : Bool) : Code :=
  (o.move (Slot.box m h),o.action (Slot.box m h))

def idle : Code := (none,.keep)

def read (d : Option Bool) (j : ℕ) : Code :=
  match d with
  | none => (none,.copy (none,j))
  | some k => (some (k,j),.keep)

def change (m : Mutation) (k : Bool) (f : Field) (h : Bool) (x : Code) : Code :=
  match m with
  | .keep => x
  | .clear => (x.1,.fill false)
  | .post _ => (x.1,.copy (none,Slot.box (if f == .pay then Slot.display k else Slot.util) h))
  | .move _ src => (some (!k,Slot.box src h),x.2)

theorem equality (m i : ℕ) (a b : Bool) :
    Slot.box m a = Slot.box i b ↔ m = i ∧ a = b := by
  cases a <;> cases b <;> simp [Slot.box] <;> omega

theorem changed (m : Mutation) (k l : Bool) (f : Field) (o : Orders) (j : ℕ) (h : Bool) :
    code (m.write k l f o) j h =
      if j = track k l f then change m k f h (code o j h) else code o j h := by
  cases m <;> cases h <;>
    simp [code,Mutation.write,change,Orders.constant,Orders.pair,Orders.take,Orders.act,equality]
      <;> split_ifs <;> rfl

theorem copied (o : Orders) (j m : ℕ) (h : Bool) (r : Ref) :
    code (o.pair m r.1 r.2) j h =
      if j = m then
        match r.1 with
        | some k => (some (k,Slot.box r.2 h),(code o j h).2)
        | none => ((code o j h).1,.copy (none,Slot.box r.2 h))
      else code o j h := by
  rcases r with ⟨_|k,u⟩ <;> cases h <;>
    simp [code,Orders.pair,Orders.take,Orders.act,equality] <;> split_ifs <;> rfl

theorem copied_else (o : Orders) (j m : ℕ) (h : Bool) (r : Option Ref) (e : j ≠ m) :
    code (transfer o m r) j h = code o j h := by
  cases r with
  | none => rfl
  | some z => exact (copied o j m h z).trans (ite_eq_right e)

theorem copied_at (o : Orders) (m : ℕ) (h : Bool) (r : Option Ref) (e : code o m h = idle) :
    code (transfer o m r) m h =
      match r with
      | none => idle
      | some a => read a.1 (Slot.box a.2 h) := by
  cases r with
  | none => exact e
  | some z =>
    rw [transfer,copied,ite_eq_left rfl,e]
    rcases z with ⟨_|k,u⟩ <;> rfl

theorem cleared_else (o : Orders) (j m : ℕ) (h : Bool) (e : j ≠ m) :
    code (o.constant m false) j h = code o j h := by
  simp [code,Orders.constant,Orders.act,equality,e]

end
end Gacs.Paper.Uniform.Live.Mail

