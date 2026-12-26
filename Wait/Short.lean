module

public import Wait.Everywhere

/-! CLAUDE_1, 22 December 2026. §16.4 → §20.2. A quarter of the spare R·Q dwells pays for
any wait after the last clean observation, whatever a strike did to the row meanwhile. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
namespace Stage
variable {p : Design} {δ : ℝ} {j : Stage p δ} {q : Event} {u v : Time} {k l d m : ℕ}

/-- The free wait after a paid observation. -/
def spareWait (s : Level) : ℕ := s.plan.R*s.Q/4

set_option exponentiation.threshold 6000 in
set_option maxRecDepth 4000 in
theorem spare_fits (s : Level) (room : Lift21.wideEnough ≤ s.plan.R)
    (cost : 4*d ≤ s.plan.R*s.Q) (span : k ≤ s.U+bridgeLimit s) (near : l ≤ 2*s.Q) :
    p₁*k+Seventeen.linkPrice*l+d+spareWait s+6 < hiFactor s.plan.R s.n := by
  have b := (period_factors s.plan.large s.n).2
  rw [Twelve.elapsed] at b
  change _ = _ + s.plan.R*s.Q at b
  have pay := Nat.mul_le_mul_right s.Q
    ((by decide : 10^20 ≤ Lift21.wideEnough).trans room)
  have q := (stages s).1
  unfold bridgeLimit at span
  unfold spareWait
  norm_num [Seventeen.linkPrice,p₁,p₀] at b pay ⊢
  omega

theorem spare_bound (room : Lift21.wideEnough ≤ j.s.plan.R)
    (timed : Timed j.r j.h u q k d) (cost : 4*d ≤ j.s.plan.R*j.s.Q)
    (span : age j.r j.h q k ≤ j.s.U+bridgeLimit j.s)
    (near : radius j.r j.h q ≤ 2*j.s.Q)
    (last : v ≤ q.t+(spareWait j.s:Time)*j.s.high) :
    v+6*j.s.high < u+j.s.next.high := by
  obtain ⟨c,price,path⟩ := timed
  have small : slope j.r j.h q k+c+spareWait j.s+6 < hiFactor j.s.plan.R j.s.n :=
    spare_fits j.s room ((Nat.mul_le_mul_left _ price).trans cost) span near
  have f := Twenty.timeline j.r j.h path
  refine lt_of_le_of_lt (add_le_add_left (last.trans (add_le_add_left f _)) _) ?_
  rw [add_assoc u,add_assoc,← add_mul,← add_mul]
  change _ < u+↑(Eleven.upper j.s.plan.R (j.s.n+1))
  rw [Eleven.upper,mul_comm (Eleven.upper j.s.plan.R j.s.n),Nat.cast_mul]
  apply add_lt_add_right
  have z := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  exact mul_lt_mul_of_pos_right (by exact_mod_cast small) z

set_option exponentiation.threshold 6000 in
set_option maxRecDepth 4000 in
theorem strip_cost (s : Level) (room : Lift21.wideEnough ≤ s.plan.R) :
    4*(stripBudget s+bridgeLimit s) ≤ s.plan.R*s.Q := by
  have pay := Nat.mul_le_mul_right s.Q
    ((by decide : 10^16 ≤ Lift21.wideEnough).trans room)
  unfold stripBudget bridgeLimit
  norm_num at pay ⊢
  omega

namespace Pending
variable {e : j.Pending} {w t b a : Time}

/-- A clean run that starts early pays for its last row and for a quarter of the spare after it. -/
theorem run_pays (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (time : a ≤ e.u+(bridgeLimit j.s:Time)*j.s.high) (piece : e.interval a t k)
    (last : e.v ≤ t+(spareWait j.s:Time)*j.s.high) :
    e.v+6*j.s.high < e.u+j.s.next.high := by
  have r := e.body f piece
  have on := Nat.lt_of_succ_lt r.inside.2
  have now := (r.before_cut on piece.2.1 le_rfl).1
  apply spare_bound room (r.approach_end on time piece.2.1) (strip_cost j.s room) _
    (j.inside_radius now).le last
  unfold age
  rw [zero_mul,add_zero]
  exact (Fin.isLt _).le.trans le_self_add

/-- A late strike followed by a wait of at most a quarter of the spare. -/
theorem NearCut.short (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (cost : 3*j.s.high ≤ w) (early : e.roomAt w) (n : e.NearCut w t b u)
    (last : e.v ≤ t+(spareWait j.s:Time)*j.s.high) :
    e.v+6*j.s.high < e.u+j.s.next.high := by
  refine run_pays f room ?_ n.prefixRow.2.1.2 last
  have first : seedAt j.s w ≤ w := by
    unfold seedAt leadIn
    have := tsub_add_cancel_of_le cost
    have pos := NNReal.coe_nonneg j.s.high
    rify at this ⊢
    linarith only [this,pos]
  exact first.trans (le_self_add.trans early)

end Pending

set_option exponentiation.threshold 6000 in
set_option maxRecDepth 4000 in
theorem spare_join (s : Level) (room : Lift21.wideEnough ≤ s.plan.R) :
    4*(stripBudget s+bridgeLimit s+joinCost s) ≤ s.plan.R*s.Q := by
  have pay := Nat.mul_le_mul_right s.Q
    ((by decide : 10^20 ≤ Lift21.wideEnough).trans room)
  have q := (stages s).1
  unfold stripBudget joinCost crossingFee pauseSpan lostAges bridgeLimit Gap15.shrinkAges
  norm_num [Seventeen.linkPrice,p₁,p₀] at pay ⊢
  omega

namespace Pending
variable {e : j.Pending} {w t b a c : Time} {n : ℕ}

/-- `separate_bound` with a quarter of the spare after the second run. -/
theorem pair_pays (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (time : a ≤ e.u+(bridgeLimit j.s:Time)*j.s.high) (r : e.interval a b m)
    (s : e.interval c t n) (bc : b ≤ c) (span : c ≤ b+(bridgeLimit j.s:Time)*j.s.high)
    (late : EarlyStrip.margin j c ≤ t) (compare : e.adjacentPeriods b c t m n)
    (last : e.v ≤ t+(spareWait j.s:Time)*j.s.high) :
    e.v+6*j.s.high < e.u+j.s.next.high := by
  have first := e.body f r
  have second := e.body f s
  have left := Nat.lt_of_succ_lt first.inside.2
  have right := Nat.lt_of_succ_lt second.inside.2
  have old := (first.before_cut left r.2.1 le_rfl).1
  have now := (second.before_cut right s.2.1 le_rfl).1
  obtain ⟨l,h,low⟩ := e.choose_turn compare
  have front : Timed j.r j.h e.u (e.seat m b) 0 (stripBudget j.s+bridgeLimit j.s) :=
    first.approach_end left time r.2.1
  have both := second.resume_end right front bc span (j.inside_radius old).le h late
  exact spare_bound room both (spare_join _ room) low (j.inside_radius now).le last

end Pending
end Stage
end
end Gacs.Paper.Frontier

#print axioms Gacs.Paper.Frontier.Stage.Pending.run_pays
#print axioms Gacs.Paper.Frontier.Stage.Pending.NearCut.short
#print axioms Gacs.Paper.Frontier.Stage.Pending.pair_pays
