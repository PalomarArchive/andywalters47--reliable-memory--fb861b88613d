module

public import Gacs.Paper.Time19.PressureLine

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
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

def sweepRoom (s : Level) (m d : ℕ) (u t : Time) :=
  u+(d:Time)*(2*s.high) ≤ t+backSpan s m

theorem sweepRoom.limit {s : Level} {m d : ℕ} (p : sweepRoom s m d u t) :
    u ≤ t+backSpan s m := le_self_add.trans p

theorem sweepRoom.next {s : Level} {m d : ℕ} (p : sweepRoom s m (d+1) u t)
    (h : t < q+2*s.high) : sweepRoom s m d u q := by
  unfold sweepRoom at p ⊢
  apply le_of_add_le_add_right (a := 2*s.high)
  rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at p
  exact p.trans ((add_le_add_left h.le _).trans_eq (by ring))

theorem Counting.budget {j : Address e.j.s} (h : Counting e c k u) (seed : Seeded)
    (ok : Ordered e c u) (left : stands e c i u) (right : stands e c j u) :
    sweepRoom e.j.s (radius e c k u) (stepsApart i j) u u := by
  have dist : stepsApart i j ≤ 2*radius e c k u := by
    have l := ok.bound seed h.mid left
    have r := ok.bound seed h.mid right
    have triangle := abs_sub_le i.val (center e.j.s) j.val
    rw [abs_sub_comm (center e.j.s) j.val] at triangle
    unfold drift at l r
    unfold stepsApart radius
    have li := abs_nonneg (i.val-center e.j.s)
    have ri := abs_nonneg (j.val-center e.j.s)
    omega
  unfold sweepRoom backSpan
  apply add_le_add_right
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  refine le_trans ?_ le_self_add
  exact_mod_cast dist

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
