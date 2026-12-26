module

public import Gacs.Paper.Control.Survivor

/-! Continuous residence past the late cutoff consumes either the new
counter or one step of the ordinary two-phase Die service. -/

@[expose] public section

namespace Gacs.Paper.Control
open Twelve Fourteen
open Ten (Input)
open scoped Control
variable {s : Level} {i : Input (S s)} {d : D s}

theorem Follows.residence (a : Follows i d) (occupied : d.kind ≠ .vac) (other : d.kind ≠ .member) :
    d.residence = i.center.2.nextResidence := by
  obtain ⟨x,rfl⟩ := a.on occupied
  rw [put_residence]
  rw [put_kind] at other
  exact ite_eq_right other

def D.remaining (z : D s) : ℕ :=
  if z.late then
    if z.residence.val = 100*s.U then Fourteen.left z.death
    else 100*s.U-z.residence.val+265
  else 0

theorem D.remaining_le (z : D s) : z.remaining ≤ 100*s.U+265 := by
  have bound : Fourteen.left z.death ≤ 265 := (Fourteen.range z.death (by decide)).2
  unfold remaining
  split_ifs <;> omega

theorem D.remaining_pos (z : D s) (h : z.late) : 0 < z.remaining := by
  have lo := (Fourteen.range z.death (by decide)).1
  rw [remaining,ite_eq_left h]
  split <;> omega

theorem Follows.spends (a : Follows i d) (old : i.center.2.late) :
    d.remaining = 0 ∨ d.remaining < i.center.2.remaining := by
  by_cases late : d.late
  case neg => exact .inl (ite_eq_right late)
  right
  have count : d.residence.val = min (100*s.U) (i.center.2.residence.val+1) := by
    rw [a.residence late.1.1 late.2.1,D.nextResidence,ite_eq_left old]
  rw [D.remaining,ite_eq_left late,D.remaining,ite_eq_left old]
  by_cases spent : i.center.2.residence.val = 100*s.U
  · have full : d.residence.val = 100*s.U := by omega
    have charge : charged i :=
      .inr (.inr (.inr (.inr (.inr (.inr ⟨old,spent⟩)))))
    have drops := Fourteen.drops i.center.2.death (by decide)
      (a.countdown old.1 late.1 charge)
    rw [ite_eq_left spent,ite_eq_left full]
    omega
  have bound : Fourteen.left d.death ≤ 265 := (Fourteen.range d.death (by decide)).2
  have below := i.center.2.residence.isLt
  rw [ite_eq_right spent]
  split <;> omega

end Gacs.Paper.Control
