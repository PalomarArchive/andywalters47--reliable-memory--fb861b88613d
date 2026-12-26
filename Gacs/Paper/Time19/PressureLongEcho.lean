module

public import Gacs.Paper.Time19.PressureTapRead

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

theorem spanMarch (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (st : stands e c i u) (early : u ≤ b) (n : ℕ) (short : b ≤ u+(n:Time)*(25*e.j.s.high)) :
    datedAge e c i b ≤ datedAge e c i u + n := by
  induction n generalizing u with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at short
    rw [early.antisymm short,Nat.add_zero]
  | succ n ih =>
    rcases le_total b (u+25*e.j.s.high) with close|late
    · exact (shortMarch seed g e c b cap clear i u early st close).trans (by omega)
    have next := clear.stay seed cap st le_self_add late
    have tick := shortMarch seed g e c (u+25*e.j.s.high) (late.trans cap) (clear.earlier late)
      i u le_self_add st le_rfl
    have rem := ih next late (short.trans_eq (by push_cast;ring))
    omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
