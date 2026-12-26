module

public import Gacs.Paper.S20.March
public import Gacs.Paper.S17.Pause

/-! Consumer F, sharper 16.4(c) needed
by 20.2(4). An inward delay link pays
the 65 calls and the pending read by distance, an outward one by
the preceding age. The original waiting
link permits a full p₁ local periods.
The island and boundary costs are kept
on the same route as the ordinary steps. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen

variable {s : Level} {L A : Layer} (r : Reader s L A) (h : History ℤ L.S)

def headAt (i : Event) := r.state (h i.x i.t)

def radius (i : Event) := ((headAt r h i).addr.val - center s).natAbs

def age (i : Event) (k : ℕ) := (headAt r h i).age.val + k*s.U

def slope (i : Event) (k : ℕ) := p₁ * age r h i k + Seventeen.linkPrice * radius r h i

inductive Reason (i j : Event) (k l : ℕ) : ℕ → ℕ → Prop
  | march (p : i.x = j.x) (a : age r h i k + 1 = age r h j l)
      (z : radius r h i = radius r h j) : Reason i j k l p₁ 0
  | inner (p : |i.x-j.x| = s.B) (a : age r h i k = age r h j l)
      (z : radius r h i+1 = radius r h j) : Reason i j k l Seventeen.linkPrice 0
  | outer (p : |i.x-j.x| = s.B) (a : age r h i k + 1 = age r h j l)
      (z : radius r h i = radius r h j+1) : Reason i j k l Seventeen.linkPrice 0
  | exception (n : ℕ) : Reason i j k l n
      (n + p₁ * (age r h i k - age r h j l) + Seventeen.linkPrice * (radius r h i - radius r h j))

/-- The displayed age and distance pay
each ordinary delay. The exceptional
charge includes time and both losses
of progress. -/
theorem toll {i j : Event} {k l n d : ℕ} (a : Reason r h i j k l n d) :
    slope r h i k + n ≤ slope r h j l + d := by
  unfold slope
  cases a <;> norm_num [Seventeen.linkPrice,p₁,p₀] <;> omega

inductive Route (u : Time) : Event → ℕ → ℕ → Prop
  | base (i : Event) (k n : ℕ) (b : i.t ≤ u+n*s.high) : Route u i k n
  | step {i j : Event} {k l n d v : ℕ} (e : Route u i k v)
      (g : Reason r h i j k l n d) (a : i.t ≤ j.t) (b : j.t ≤ i.t+n*s.high) :
      Route u j l (v+d)

/-- Along the alternate path in 16.4
no loss factor is needed per age.
Ordinary sibling delays telescope,
with every exceptional cost retained. -/
theorem timeline {u : Time} {i : Event} {k d : ℕ} (a : Route r h u i k d) :
    i.t ≤ u+(↑(slope r h i k + d : ℕ))*s.high := by
  induction a with
  | base i k n b =>
    exact b.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left _ _)) zero_le) _)
  | @step i j k l n d v _ g _ b ih =>
    have f : slope r h i k + v + n ≤ slope r h j l + (v+d) := by
      have := toll r h g
      omega
    refine b.trans ((add_le_add_left ih _).trans ?_)
    rw [add_assoc,← add_mul,← Nat.cast_add]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr f) zero_le) _

structure Slow (u v : Time) where
  i : Event
  turns : ℕ
  cost : ℕ
  last : v ≤ i.t + (2*s.Q:Time)*s.high
  delay : Route r h u i turns cost
  span : age r h i turns ≤ s.U+2*s.Q
  near : radius r h i ≤ 2*s.Q
  debit : 2*cost ≤ s.plan.R*s.Q

/-- The alternate route for an ongoing
dwell forces a strict end before the
upper period, including up to 2Q steps
from the last observed advance. Six lower dwells remain for
the two end margins of the lower tests. -/
theorem upper_margin {u v : Time} (k : Slow r h u v) : v+6*s.high < u+s.next.high := by
  have j : slope r h k.i k.turns + k.cost + 2*s.Q + 6 < hiFactor s.plan.R s.n := by
    have b := (period_factors s.plan.large s.n).2
    rw [Twelve.elapsed] at b
    change _ = _ + s.plan.R*s.Q at b
    have room : 1000 ≤ s.plan.R := by
      refine le_trans ?_ s.plan.ample
      exact le_trans (by decide : 1000 ≤ 9^3*(9+1))
        (Nat.mul_le_mul (Nat.pow_le_pow_left s.plan.wide _) (Nat.add_le_add_right s.plan.wide _))
    have g := Nat.mul_le_mul_right s.Q room
    have q := (stages s).1
    have := k.span
    have := k.near
    have := k.debit
    unfold slope
    norm_num [Seventeen.linkPrice,p₁,p₀] at b ⊢
    omega
  have f := timeline r h k.delay
  refine lt_of_le_of_lt (add_le_add_left (k.last.trans (add_le_add_left f _)) _) ?_
  rw [add_assoc u,add_assoc,← add_mul,← add_mul]
  change _ < u+↑(upper s.plan.R (s.n+1))
  rw [upper,mul_comm (upper s.plan.R s.n),Nat.cast_mul]
  apply add_lt_add_right
  have z := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  exact mul_lt_mul_of_pos_right (by exact_mod_cast j) z

theorem upper_period {u v : Time} (k : Slow r h u v) : v < u+s.next.high :=
  le_self_add.trans_lt (upper_margin r h k)

end
end Gacs.Paper.Twenty
