module

public import Gacs.Paper.Uniform.LivePeriod23

/-! §19.4. The three narrow words present at the first Compute call. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t : ℕ}

theorem EmptyMail.words (h : EmptyMail v d) (root : Turn.seat s.next x = 0) (a : inside s.next i) :
    let read := lines (current (d.site v x (date s.next i s.next.compute) i))
    read 2 = lines (current (d.site v x 0 i)) 2 ∧
    read 4 = lines (current (d.site v (peer s.next x false) 0 i)) 2 ∧
    read 6 = lines (current (d.site v (peer s.next x true) 0 i)) 2 := by
  obtain ⟨y,f⟩ := h.cost
  have run := Line23.coldRun (v:=v) (d:=d) h.cold
  have own := Line23.own_util run f h.mode root a false
    (t:=Line23.day s.next 0+date s.next i s.next.compute)
    (by rw [Line23.opens_zero]; exact Nat.zero_le _) le_rfl
  have left := Line23.side_util run f h.mode f.ample root a false false
  have right := Line23.side_util run f h.mode f.ample root a true false
  rw [Line23.day_zero,Line23.opens_zero,Nat.zero_add] at own left right
  exact ⟨own,left,right⟩

end
end Gacs.Paper.Uniform.Live.Desk.Wave
