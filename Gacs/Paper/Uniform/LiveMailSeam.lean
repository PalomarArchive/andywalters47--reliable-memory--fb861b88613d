module

public import Gacs.Paper.Uniform.LiveMailEdge

/-! §18.1. Directed seam at the last posting and the first
receiving address. The neighbor is the actual adjacent
colony, carrying its own register and clock. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t : ℕ}

open Mail

namespace Seed
variable (a : t ≤ 132*s.next.process) (r : Turn.seat s.next x = 0)
    (b : within s.next i)
include a r b

theorem outer (k : Bool) (endAt : i+1 = s.next.Q) :
    (d.node v x t k i).side k = (d.node v (peer s.next x k) t k 0).center ∧
      link s.next (d.node v x t k i) k = .touching := by
  have l := (stages s.next).1
  have y : within s.next 0 := ⟨le_rfl,by omega⟩
  obtain ⟨u,f⟩ := joint (k:=k) (d:=d) (v:=v) a r b (peer_root r k) y k
    (by cases k <;> simp [peer,Mail.place,dir,sign] <;> omega)
  have diff : Mail.place s.next k 0 ≠ Mail.place s.next k i+dir k := by
    cases k <;> simp [Mail.place,dir] <;> omega
  exact ⟨u,f.trans ((ite_eq_right diff).trans (ite_eq_left
    ⟨(Mail.leading _ _ _).mpr (by omega),(trailing _ _ _).mpr rfl⟩))⟩

theorem inner (k : Bool) (start : i=0) :
    (d.node v x t k i).side (!k) =
        (d.node v (peer s.next x (!k)) t k (s.next.Q-1)).center ∧
      link s.next (d.node v x t k i) (!k) = .touching := by
  have l := (stages s.next).1
  have y : within s.next ((s.next.Q:ℤ)-1) := by unfold Mail.within; omega
  obtain ⟨u,f⟩ := joint (k:=k) (d:=d) (v:=v) a r b (peer_root r (!k)) y (!k)
    (by cases k <;> simp [peer,Mail.place,dir,sign] <;> omega)
  have diff : Mail.place s.next k ((s.next.Q:ℤ)-1) ≠ Mail.place s.next k i+dir (!k) := by
    cases k <;> simp [Mail.place,dir] <;> omega
  exact ⟨u,f.trans ((ite_eq_right diff).trans (ite_eq_left
    ⟨(trailing _ _ _).mpr start, by rw [Bool.not_not]; exact (Mail.leading _ _ _).mpr rfl⟩))⟩

end Seed

end
end Gacs.Paper.Uniform.Live.Desk.Wave

