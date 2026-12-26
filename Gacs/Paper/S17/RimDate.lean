module

public import Gacs.Paper.S17.RimBoth
public import Gacs.Paper.Gap15.Sector

/-! G → F. Price the whole direct clean-core edge argument in upper dwells at the protected lower level. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Seventeen.Locus

/-- Width remaining after the long clean-column test already
puts every pair of overlapping pitches in the two end sectors. -/
theorem dry_slender (w : narrowOverlap s x y) :
    3*(s.next.B:ℤ) < 4*|y-x| := by
  have wide := reach_modulus s
  have tiny : 4*(2*(edgeWidth s:ℤ)+1) < s.Q := by
    rw [edgeWidth,show healSpan = 43 by decide]
    omega
  have v := mul_lt_mul_of_pos_right tiny (by exact_mod_cast (limits s).2.1 : (0:ℤ) < s.B)
  unfold narrowOverlap at w
  rw [(limits s).1,Nat.cast_mul] at w ⊢
  rw [mul_assoc] at v
  omega

/-- All dates inspected in the physical exposure estimate
fit in the two strips, even after a full decoder lookback. -/
theorem short_calendar (early : 15000127924*s.high ≤ v)
    (shift : t < v+Nineteen.lookback s) :
    ∃ a, 2*s.high ≤ a ∧ v = a+15000127922*s.high ∧ t ≤ a+reachSpan s := by
  have hold : 15000127922*s.high ≤ v :=
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans early
  obtain ⟨a,k⟩ := exists_add_of_le hold
  rw [add_comm] at k
  have eq : 15000127924*s.high = 2*s.high+15000127922*s.high := by ring
  refine ⟨a,le_of_add_le_add_right (eq.ge.trans (early.trans k.le)),k,shift.le.trans ?_⟩
  rw [k,add_assoc]
  apply add_le_add_right
  unfold Nineteen.lookback reachSpan
  push_cast
  change 15000127922*s.high + 2*(s.Q:Time)*s.high ≤ _
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast (show 15000127922 + 2*s.Q ≤ 10000000*s.Q by
    have := reach_modulus s
    omega)

/-- The common prefix after the two old-stock motions still
contains the entire required joint budget. -/
theorem no_dual_window (s : Level) (a : Time) :
    a+4000127922*s.high+11000000000*s.high = a+15000127922*s.high := by ring

end
end Gacs.Paper.Frontier
