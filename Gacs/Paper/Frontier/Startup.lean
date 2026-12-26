module

public import Gacs.Paper.Frontier.StartupGoal
public import Gacs.Paper.Frontier.DuetImpactDistant

/-! #4867. The startup guard tests the decoded upper history itself.
The direct late strike has a date in the retention band and lies inside
the wider guard. It is a genuine damage letter even after conflict
filtering. This rules out the disputed branch before any age estimate.
The earlier-hit and dry cases still use the existing Impact.distant. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk.Impact
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Cradle.Glass
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000

theorem late_band (s : Level) (y : ℤ) {z w : Time}
    (active : Ten.active s.next.high 0 z)
    (late : w+600*(s.Q:Time)*s.high ≤ z) :
    Ten.band (Eleven.size s.plan.large s.n)
      (Eleven.size s.plan.large (s.n+1)) (Ten.point y z) := by
  have lo : (1:ℝ) ≤ upper s.plan.R s.n := by
    exact_mod_cast (scales_pos s.plan.large s.n).2.2
  have q : (210:ℝ) ≤ s.Q := by exact_mod_cast (stages s).1
  have hi := active.2
  rw [← NNReal.coe_le_coe] at late hi
  simp only [Level.high,Level.next] at late hi
  push_cast at late hi
  simp only [Ten.band,Eleven.size,Ten.point,neg_neg]
  constructor
  · linarith! only [Nat.lt_floor_add_one (z:ℝ),late,w.prop,lo,
      mul_le_mul_of_nonneg_right q (show 0 ≤ (upper s.plan.R s.n:ℝ) by positivity)]
  · linarith! only [hi,Nat.floor_le z.prop]

theorem startupHit : StartupHit := by
  intro g j o y t z w capture hit late
  have guard : Twenty.guarded j.r j.h o 0 true :=
    capture.2.1 0 zero_le (capture.1.trans (by rw [zero_add,two_mul];exact le_self_add))
  refine ⟨guard,?_,Ten.band_boot ((Ten.damage_iff ..).mpr hit.2.2)
    (late_band j.s y hit.2.1 late)⟩
  have d := Ten.in_I.mp hit.1
  apply Ten.in_I.mpr
  simp only [Bool.false_eq_true,ite_false,ite_true] at d ⊢
  omega

theorem startupRemote : Remote := by
  intro g j o y t z q a w d i n mask _ _ _ capture _ hit _ _ _ late
  obtain ⟨guard,inside,mark⟩ := startupHit (g:=g) capture hit late
  exact False.elim (guard z hit.2.1 ⟨y,inside,(marked_iff j.r j.h y z).mpr mark⟩)

theorem initialTape : Cradle.Glass.EarlyRest := distant startupRemote

theorem startupPin : StartupPin :=
  ⟨Ten.linkedDeletion,Ten.startupLocal,Eleven.startupPrices,SelfOrg.startupExit,
    startupHit,startupRemote,initialTape⟩

end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk.Impact
