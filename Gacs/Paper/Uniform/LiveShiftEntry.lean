module

public import Gacs.Paper.Uniform.LiveDrainClock

/-! §§18, 19.4. What a period needs from the run before it: the program's
price, its mode, and the clock. Mail left on the lanes is of no account. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Scheduled
open Twelve Seventeen Template Access Mail Drainage
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n : ℕ}

def untilAt (s : Level) (n : ℕ) := zeroAt s n + 132*s.process

structure Ready (v : Literal p m) (d : Seed s) (n : ℕ) : Prop where
  fee : ∃ y : Wave.Triple s, Funded v (task y)
  mode : p.mode = .guarded
  clock : ∀ t, zeroAt s.next n ≤ t → t < untilAt s.next n → Aligned v d t

theorem overlap (s : Level) (n : ℕ) :
    Drainage.startAt s n < untilAt s n ∧ untilAt s n < Drainage.startAt s (n+1) := by
  have a := priceMail s
  have b := stages s
  unfold Drainage.startAt untilAt
  rw [offsetStep]
  split_ifs <;> omega

theorem primary (a : EmptyMail v d) : Ready v d 0 := by
  refine ⟨a.cost,a.mode,?_⟩
  intro t _ hi
  change t < 0+132*s.next.process at hi
  exact d.earlyCold v a.cold (by omega)

namespace Ready
variable (cfg : Ready v d n)
include cfg

theorem running : Line23.Running v d n :=
  fun t lo hi => cfg.clock t (le_trans (Nat.le_add_right _ _) lo) hi

variable (root : Turn.seat s.next x = 0) (a : inside s.next i)
include root a

/-- The three narrow words at the period's first Compute call. -/
theorem words :
    let now := zeroAt s.next n+date s.next i s.next.compute
    let o := Drainage.startAt s.next n
    (d.memo v x now i).narrow 2 = (d.memo v x o i).narrow 2 ∧
    (d.memo v x now i).narrow 4 = (d.memo v (peer s.next x false) o i).narrow 2 ∧
    (d.memo v x now i).narrow 6 = (d.memo v (peer s.next x true) o i).narrow 2 := by
  obtain ⟨y,f⟩ := cfg.fee
  have late : Line23.opens s.next n ≤ Line23.day s.next n+date s.next i s.next.compute := by
    have := priceMail s.next
    unfold Line23.opens date
    split <;> omega
  exact ⟨Line23.own_util cfg.running f cfg.mode root a false late le_rfl,
    Line23.side_util cfg.running f cfg.mode f.ample root a false false,
    Line23.side_util cfg.running f cfg.mode f.ample root a true false⟩

theorem mark (lo : zeroAt s.next n+date s.next i s.next.compute ≤ t) (hi : t ≤ untilAt s.next n)
    (j : Bool) : ((d.memo v x t i).latch.port j).adj = true := by
  obtain ⟨y,f⟩ := cfg.fee
  exact Line23.marked_ cfg.running f cfg.mode f.ample root a j lo hi

end Ready

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Scheduled
