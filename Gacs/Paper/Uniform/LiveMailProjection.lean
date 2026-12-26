module

public import Gacs.Paper.Uniform.LivePeriod23

/-! §18.3 → 19.4. The actual wide payload at the first Compute call. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Twenty Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t : ℕ}

namespace EmptyMail
variable (h : EmptyMail v d) (room : Slot.boxes ≤ mailCount s)
    (root : Turn.seat s.next x = 0) (a : inside s.next i)
include h root a

theorem source (k pay b : Bool) (e : t ≤ date s.next i s.next.compute) :
    let n : Box s := ⟨Slot.box (originSlot k pay) b,
      ((occupiedSlot.origin k pay).fits b).trans_le room⟩
    d.array v (x+i) t (mailAt n) = d.array v (x+i) 0 (mailAt n) := by
  obtain ⟨y,f⟩ := h.cost
  have g := Line23.own_wide (Line23.coldRun (v:=v) (d:=d) h.cold) f h.mode root a room k pay b
    (t:=t) (by rw [Line23.opens_zero]; exact Nat.zero_le _) (by rwa [Line23.day_zero,Nat.zero_add])
  rwa [Line23.opens_zero] at g

theorem packet (j pay b : Bool) :
    let n : Box s := ⟨Slot.box (into j pay) b,
      ((occupiedSlot.receipt j pay).fits b).trans_le room⟩
    let u : Box s := ⟨Slot.box (originSlot (!j) pay) b,
      ((occupiedSlot.origin (!j) pay).fits b).trans_le room⟩
    d.array v (x+i) (date s.next i s.next.compute) (mailAt n) =
      d.array v (peer s.next x j+i) 0 (mailAt u) := by
  obtain ⟨y,f⟩ := h.cost
  have g := Line23.side_wide (Line23.coldRun (v:=v) (d:=d) h.cold) f h.mode f.ample root a room j pay b
  rwa [Line23.opens_zero,Line23.day_zero,Nat.zero_add] at g

end EmptyMail

end
end Gacs.Paper.Uniform.Live.Desk.Wave
