module

public import Gacs.Paper.Uniform.LiveRecoverPulse

/-! §19.1. Each expression register receives its requested value at the billed time, including denominator zero. The coefficient layout is the packet’s own bit representation. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

namespace Op
variable {g : ℕ} {x : Trace} {a : Seed} {o : Op}

abbrev Tick (d : ℕ) (x : Trace) (g t : ℕ) (o : Op) :=
  Plays (RS.width d) x t (Parity.charge (RS.width d)) (run (RS.width d) g o)

theorem copyOut (p : Plays (RS.width d) x t 1 (Parity.place j k)) (h : k < Slot.boxes) :
    sheet d x (t+1) k = sheet d x t j := funext fun i => placed p i.isLt h

theorem loading (p : Tick d x g t (.load k a)) (h : k < Slot.boxes) :
    sheet d x (t+Parity.charge (RS.width d)) k = a.value g (bank d x t) := by
  obtain ⟨u,v⟩ := unroll p
  rw [v k h,time]
  funext i
  have q := u 0 (show 0 < 1 by decide) _ i.isLt _ h
  rw [body,written] at q
  exact q.trans (by cases a <;> rfl)

theorem times (p : Tick d x g t (.join k true)) (safe : left < k) (h : k < Slot.boxes) :
    sheet d x (t+Parity.charge (RS.width d)) k =
      Wire.mul (sheet d x t (k+1)) (sheet d x t k) := by
  obtain ⟨u,v⟩ := unroll p
  rw [v k h,time]
  rw [body,time] at u
  exact changed u h (observed_slot _ _ _ _) (available_slot u safe h)

theorem plus (p : Tick d x g t (.join k false)) (h : k < Slot.boxes) :
    sheet d x (t+Parity.charge (RS.width d)) k =
      Wire.plus (sheet d x t (k+1)) (sheet d x t k) := by
  obtain ⟨u,v⟩ := unroll p
  rw [v k h,time]
  rw [body,time,flipInto] at u
  obtain ⟨b,c⟩ := split_run (v:=1) u
  rw [show t + 2 = t+1+1 from rfl,copyOut c h]
  funext i
  have q := b 0 (by decide) _ i.isLt denominator (by decide)
  rw [written] at q
  exact q

theorem reciprocate (p : Tick d x g t (.inv k)) (h : k < Slot.boxes) :
    sheet d x (t+Parity.charge (RS.width d)) k =
      Wire.reciprocal (sheet d x t k) := by
  obtain ⟨u,v⟩ := unroll p
  rw [v k h,time]
  rw [body,time,reciprocalInto] at u
  obtain ⟨source,rest⟩ := split_run u
  obtain ⟨main,last⟩ := split_run rest
  rw [← Nat.add_assoc,← Nat.add_assoc,copyOut last h,← copyOut source (by decide)]
  exact invert main

end Op

end Gacs.Paper.Uniform.Live.Recover.Tree

