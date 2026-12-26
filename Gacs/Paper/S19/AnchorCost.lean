module

public import Gacs.Paper.S19.Activation
public import Gacs.Paper.S20.Before
public import Gacs.Paper.S20.Cluster

/-! §19.5. The direct computation test pays the complete backward search and the guard on every required low-level switch. -/

@[expose] public section

namespace Gacs.Paper.Nineteen
open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A) (h : History ℤ L.S) (x : ℤ)

variable {r h x} {a z v t : Time}

/-- After charging the one-H* anchor search, the second H*
still pays the full structural lookback, the earlier split
test and one dwell of observation lag. -/
theorem anchor_room (s : Level) (room : 400000000 ≤ s.plan.R) :
    (lookback s:Time)+56000001*s.high ≤ s.next.high := by
  let R := s.plan.R
  let n := s.n
  have h : 2*Q R n+56000001 ≤ hiFactor R n := by
    have size : 210 ≤ Q R n := (stages s).1
    have k : 400000000 ≤ R := room
    have t := Nat.mul_le_mul_right (Q R n) k
    exact le_trans (show 2*Q R n+56000001 ≤ R*Q R n by omega)
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < P R n+1)).trans (Nat.le_add_right _ _))
  have t := Nat.mul_le_mul_right (upper R n) h
  rw [Nat.add_mul,mul_comm (hiFactor R n)] at t
  change (↑(2*Q R n*upper R n):Time)+56000001*(↑(upper R n):Time) ≤ ↑(upper R (n+1))
  rw [Eleven.upper]
  exact_mod_cast t

/-- Every candidate examined by the historical gate is
inside the direct computation rectangle. This includes an
older, exactly expiring structural entry and the preceding
mark test, but does not assume that the rectangle is dry. -/
theorem gate_inside (room : 400000000 ≤ s.plan.R) (date : a ≤ t)
    (last : t ≤ a+2*s.next.high)
    (before : v ≤ t) (lag : t ≤ v+s.next.high)
    (early : z ≤ v) (near : v ≤ z+lookback s)
    {w : Time} (l : z < w+56000001*s.high) (k : w ≤ z+3*s.high) :
    Ten.active s.next.high a w := by
  have bound := anchor_room s room
  constructor
  · refine ((date.trans lag).trans (add_le_add_left near _)).trans_lt ?_
    calc
      _ < w+56000001*s.high+lookback s+s.next.high :=
        add_lt_add_left (add_lt_add_left l _) _
      _ = w+((lookback s:Time)+56000001*s.high)+s.next.high := by ring
      _ ≤ w+s.next.high+s.next.high := add_le_add_left (add_le_add_right bound _) _
      _ = _ := by ring
  have paid : 3*s.high ≤ s.next.high :=
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 56000001) zero_le).trans
      (le_add_self.trans bound)
  exact k.trans ((add_le_add (early.trans (before.trans last)) paid).trans_eq (by ring))

/-- On a dry direct test no extra no-damage premise is needed
for any structural stamp or any date used by the anchor search. -/
theorem reserve_search (room : 400000000 ≤ s.plan.R)
    (none : ∀ w, ¬Twenty.smudge s L h x a w)
    (date : a ≤ t) (last : t ≤ a+2*s.next.high)
    (before : v ≤ t) (lag : t ≤ v+s.next.high)
    (early : z ≤ v) (near : v ≤ z+lookback s) :
    reserve s L h x z := by
  rintro w l k ⟨y,region,hit⟩
  exact none w ⟨y,region,gate_inside room date last before lag early near l k,hit⟩

end
end Gacs.Paper.Nineteen
