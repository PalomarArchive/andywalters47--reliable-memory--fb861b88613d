module

public import Gacs.Paper.Uniform.LiveResumeRange
public import Gacs.Paper.Uniform.LiveShiftEntry

/-! §§18,19.5. On the synchronous wave both scalar information and redundant rails remain unchanged from each site's own Finish until its local Compute, even with the new mail already moving. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Scheduled
open Twelve Seventeen Template Access Mail Drainage
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t T n r : ℕ}


namespace Ready
variable (cfg : Ready v d n) (root : Turn.seat s.next x = 0) (a : inside s.next i)
include cfg root a

/-- The offered word stands from the cell's own first row to its Compute row. -/
theorem steady (lo : zeroAt s.next n+(if n = 0 then 0 else skew s.next i) ≤ t)
    (hi : t ≤ zeroAt s.next n+date s.next i s.next.compute) (b : Bool) :
    (d.memo v x t i).narrow (Slot.box Slot.util b) =
      (d.memo v x (zeroAt s.next n+(if n = 0 then 0 else skew s.next i)) i).narrow
        (Slot.box Slot.util b) := by
  have q := priceMail s.next
  have st := stages s.next
  have sk := sides s.next i a
  obtain ⟨y,f⟩ := cfg.fee
  induction t,lo using Nat.le_induction with
  | base => rfl
  | succ t lo ih =>
    unfold date at hi ih
    have ck := cfg.clock t (by omega) (by unfold untilAt; omega)
    have age : Line23.tick v d t (x+i) < s.next.compute := by
      rw [Line23.tick_at ck,Line23.home_seat root a]
      have e : count s.next i t = s.next.U*n+(t-zeroAt s.next n-skew s.next i)/132 := by
        unfold count zeroAt
        unfold zeroAt at lo
        by_cases z : n = 0
        · subst z; simp
        rw [ite_eq_right z] at lo
        omega
      rw [e,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
      omega
    have g := (Line23.thin_plane f cfg.mode).keep t (x+i) ck age false b
    change (d.memo v 0 (t+1) (x+i)).narrow _ = (d.memo v 0 t (x+i)).narrow _ at g
    rw [Line23.memo_move,Line23.memo_move] at g
    exact g.trans (ih (by omega))

theorem ordinary (low : count s.next i t % s.next.U ≤ 3*s.next.Q)
    (lo : zeroAt s.next n ≤ t) (hi : t < zeroAt s.next (n+1)) (b : Bool) :
    (d.memo v x t i).narrow (Slot.box Slot.util b) =
    (d.memo v x (Drainage.startAt s.next n) i).narrow (Slot.box Slot.util b) := by
  obtain ⟨w,u⟩ := low_site (n:=n) a low lo hi
  have q := priceMail s.next
  have sk := sides s.next i a
  change t < zeroAt s.next n + _ + _ at u
  refine (cfg.steady root a ?_ ?_ b).trans (cfg.steady root a ?_ ?_ b).symm
  · by_cases z : n = 0
    · rw [ite_eq_left z]; exact lo
    rw [ite_eq_right z]; exact w z
  · unfold date; omega
  · unfold Drainage.startAt
    split <;> omega
  unfold Drainage.startAt date
  split <;> omega

end Ready

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Scheduled

