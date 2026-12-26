module

public import Gacs.Paper.Gap15.ClockBodyBound

/-! G · §16.4 → §20.2. Charge the time to reconstruct a common age floor, one allowance for the loss across an island and the longest first countdown. These are bounds in the proof only, with no new delay in the machine. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {i : ℕ}


/-- One width times the allowed charge for either the interval
from an observation to a new clean warm row or its age loss. -/
def bridgeLimit (s : Level) : ℕ := 10000000000000*s.Q
def pauseSpan (s : Level) := bridgeLimit s + 2+1344*s.Q+2953
def lostAges (s : Level) := bridgeLimit s + (Gap15.shrinkAges+2)*s.Q
def joinCost (s : Level) := crossingFee (pauseSpan s) (lostAges s) (2*s.Q)

set_option exponentiation.threshold 6000 in
set_option maxRecDepth 4000 in
theorem fits_join (s : Level) (room : Lift21.wideEnough ≤ s.plan.R) :
    2*(stripBudget s+bridgeLimit s + joinCost s) ≤ s.plan.R*s.Q := by
  have h : 10^16 ≤ s.plan.R :=
    (by decide : 10^16 ≤ Lift21.wideEnough).trans room
  have pay := Nat.mul_le_mul_right s.Q h
  have q := (stages s).1
  unfold stripBudget joinCost crossingFee pauseSpan lostAges bridgeLimit Gap15.shrinkAges
  norm_num [Seventeen.linkPrice,p₁,p₀] at pay ⊢
  omega

theorem depth_eq (s : Level) (a : Time) :
    depthTime s a (2*s.Q) = a + ((2+1344*s.Q:ℕ):Time)*s.high := by
  unfold depthTime paidPitch
  push_cast
  ring

theorem restart_time {w : Time}
    (early : a ≤ w+(bridgeLimit j.s:Time)*j.s.high)
    (cut : v ≤ EarlyStrip.margin j (depthTime j.s a (2*j.s.Q))) (x : ℤ) :
    v+(j.calls x v:Time)*j.s.high ≤ w+(pauseSpan j.s:Time)*j.s.high := by
  have upper : j.calls x v ≤ 133 := (march_range _).2
  have h := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr upper) (zero_le : (0:Time) ≤ j.s.high)
  apply le_trans (add_le_add cut h)
  rw [EarlyStrip.margin,depth_eq]
  apply le_trans (add_le_add_left (add_le_add_left
    (add_le_add_left early _) _) _)
  unfold pauseSpan
  push_cast
  exact le_of_eq (by ring)

end Stage

end
end Gacs.Paper.Frontier
