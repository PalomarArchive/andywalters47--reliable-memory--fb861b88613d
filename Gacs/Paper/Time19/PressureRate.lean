module

public import Gacs.Paper.Time19.PressureSource

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section


namespace Pressure
open Control
open Ten (Input)

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x c y : ℤ} {a b t u v q : Time}
  {r : Bool} {i : Address j.s}

theorem below.back {s : Level} (h : below s t) (le : q ≤ t) : below s q :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left le zero_le) h

theorem liveAge.early {s : Level} {d : D s} (h : liveAge s d q) (time : below s q)
    (on : d.kind.live) : d.core.val.age.val < s.compute :=
  Nat.cast_lt.mp (lt_of_mul_lt_mul_right ((h on).trans_lt time) zero_le)

theorem rate {s : Level} {a b : ℕ} (back : (b:Time)*s.low ≤ 4*q)
    (delay : q+s.low/4 ≤ t) (advanced : a ≤ b+1) : (a:Time)*s.low ≤ 4*t := by
  calc
    _ ≤ (b+1:Time)*s.low := mul_le_mul_of_nonneg_right (by exact_mod_cast advanced) zero_le
    _ = (b:Time)*s.low+s.low := by ring
    _ ≤ 4*q+s.low := add_le_add_left back _
    _ = 4*(q+s.low/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left delay zero_le

def ringAge (j : Stage p δ) (c : ℤ) (q : Time) :=
  ∀ z : Address j.s, (col j c z.val q).core.val.addr = z → liveAge j.s (col j c z.val q) q

theorem ringAge.compass (h : ringAge j c q) (see : (atCol j c i.val q).adjacent r = true)
    (pos : ((atCol j c i.val q).side r).2.core.val.addr.val = i.val + sign r) :
    liveAge j.s ((atCol j c i.val q).side r).2 q := by
  have eq := sameRootSide see pos
  have h₁ := h ((atCol j c i.val q).side r).2.core.val.addr (by rw [eq])
  rw [eq] at h₁
  exact h₁
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
