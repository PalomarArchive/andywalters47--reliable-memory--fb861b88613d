module

public import Gacs.Paper.S17.PatchChoice

/-! §20.2. Locate the actual lower island relative to the first and last clock observations. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable (e : j.RecoveryWindow)

/-- A lower injury can matter only after the first actual capture.
In particular the settling interval cannot inherit an old hit. -/
def impact (t : Time) := e.u < t ∧ smudge j.s j.L j.h e.y e.a t

theorem recent_hit (first : captures j.r j.h e.y e.u)
    (back : e.u ≤ a+2*j.s.high)
    (pre : a < t+4*j.s.high) (hit : smudge j.s j.L j.h e.y e.a t) :
    e.impact t := by
  refine ⟨?_,hit⟩
  by_contra! old
  obtain ⟨y,q,_,bad⟩ := hit
  apply first.1.2.1 y q t (old.trans le_self_add) _ bad
  have short := back.trans_lt (add_lt_add_left pre (2*j.s.high))
  rw [add_assoc,←add_mul] at short
  apply short.trans_le
  rw [Fifteen.splitT,tau,←mul_assoc]
  have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
  rw [p,show p₂ = 2838 by rfl]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem impact_clear (first : captures j.r j.h e.y e.u)
    (back : e.u ≤ a+2*j.s.high) (stop : b ≤ e.v)
    (none : ¬∃ w, e.impact w ∧ w ≤ b+3*j.s.high) : j.pitchGuard e.y a b :=
  e.watch_clear back stop (fun w l u hit => none ⟨w,e.recent_hit first back l hit,u⟩)

/-- No earlier damage near the first date is all that the two clear readings use. -/
theorem recent_quiet (first : unhurt j.s j.L j.h e.y e.u)
    (back : e.u ≤ a+2*j.s.high)
    (pre : a < t+4*j.s.high) (hit : smudge j.s j.L j.h e.y e.a t) :
    e.impact t := by
  refine ⟨?_,hit⟩
  by_contra! old
  obtain ⟨y,q,_,bad⟩ := hit
  apply first y q t (old.trans le_self_add) _ bad
  have short := back.trans_lt (add_lt_add_left pre (2*j.s.high))
  rw [add_assoc,←add_mul] at short
  apply short.trans_le
  rw [Fifteen.splitT,tau,←mul_assoc]
  have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
  rw [p,show p₂ = 2838 by rfl]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem impact_quiet (first : unhurt j.s j.L j.h e.y e.u)
    (back : e.u ≤ a+2*j.s.high) (stop : b ≤ e.v)
    (none : ¬∃ w, e.impact w ∧ w ≤ b+3*j.s.high) : j.pitchGuard e.y a b :=
  e.watch_clear back stop (fun w l u hit => none ⟨w,e.recent_quiet first back l hit,u⟩)

/-- All direct lower injuries lie in a time span strictly less
than fifteen upper bounds on lower dwells. -/
theorem close_by (one : e.impact t) (two : smudge j.s j.L j.h e.y e.a v) :
    t < v+15*j.s.high ∧ v < t+15*j.s.high := by
  have near := brief j.r j.h e.guarded one.2 two
  change |(t:ℝ)-v| < 15*(j.s.high:ℝ) at near
  rw [abs_lt] at near
  constructor <;> rw [←NNReal.coe_lt_coe] <;> push_cast <;> linarith only [near]

theorem prior_impact (hit : e.impact t)
    (back : e.u ≤ a+2*j.s.high) (stop : b ≤ e.v)
    (lead : b+20*j.s.high ≤ t) : j.pitchGuard e.y a b := by
  refine e.watch_clear back stop ?_
  intro w _ upper also
  have close := (e.close_by hit also).1
  have late := (lead.trans_lt close).trans_le (add_le_add_left upper (15*j.s.high))
  rw [add_assoc,←add_mul] at late
  exact late.not_ge (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)

theorem after_impact (hit : e.impact t)
    (lead : t+20*j.s.high ≤ a) (stop : b ≤ e.v) : j.pitchGuard e.y a b := by
  refine e.watch_clear ((hit.1.le.trans (le_self_add.trans lead)).trans le_self_add) stop ?_
  intro w back _ also
  have close := (e.close_by hit also).2
  have late := (lead.trans_lt back).trans (add_lt_add_left close (4*j.s.high))
  rw [add_assoc,←add_mul] at late
  exact late.not_ge (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
