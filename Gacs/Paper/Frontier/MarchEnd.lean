module

public import Gacs.Paper.Frontier.MarchBase

/-! §16.4 → §18.1. Charge the inward sweep and startup
margin once. The rest of the current period is a common
addend, independent of the observation date. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

theorem deepPrice (s : Level) (w : Time) :
    depthTime s w (2*s.Q)+2820*s.high ≤ w+1360*(s.Q:Time)*s.high := by
  have h := (stages s).1
  have k := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=Time) |>.mpr (show 2 + 810*s.Q + 2*s.Q*267 + 2820 ≤ 1360*s.Q by omega))
    (zero_le : (0:Time) ≤ s.high)
  push_cast at k
  unfold depthTime paidPitch
  push_cast
  calc
    _ = w + (2+810*(s.Q:Time)+2*s.Q*267+2820)*s.high := by ring
    _ ≤ _ := add_le_add_right k _

namespace BodyStrip
variable (body : j.BodyStrip o a b i)
include body

theorem prefixPrice (on : n < j.s.Q) (late : EarlyStrip.margin j a ≤ w)
    (young : (stateRow j.r j.h o w n).age.val ≤ Gap15.stopAt j.s) :
    EarlyStrip.startCost j o (depthTime j.s w (2*j.s.Q)) b
      (w+1900*(j.s.Q:Time)*j.s.high+
       (((j.s.U-(stateRow j.r j.h o w n).age.val)*132:ℕ):Time)*j.s.high) := by
  intro x v lo start hi now
  have z := body.rear on late young lo hi now.1
  have first := start.trans (deepPrice j.s w)
  have bound : reserve j.s (age j.r j.h ⟨x,v⟩ 0) (radius j.r j.h ⟨x,v⟩) (j.calls x v) ≤
      540*j.s.Q+(j.s.U-(stateRow j.r j.h o w n).age.val)*132 := by
    simp only [age,zero_mul,add_zero,reserve]
    have count : j.calls x v ≤ 133 := (march_range (j.data x v).marchWait).2
    have q := (stages j.s).1
    omega
  have mul := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time) |>.mpr bound)
    (zero_le : (0:Time) ≤ j.s.high)
  refine (add_le_add first mul).trans_eq ?_
  rw [Nat.cast_add,Nat.cast_mul (m:=540),Nat.cast_ofNat]
  ring

end BodyStrip
end
end Gacs.Paper.Frontier.Stage
