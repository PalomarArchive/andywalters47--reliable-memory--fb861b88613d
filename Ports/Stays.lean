module

public import Ports.Door
public import Soundings23.Link

/-! CLAUDE_1, 23 December 2026. §§17.2, 19.5, 20.7. A captured word of a neighbour across a strike. The narrow window of
every visible neighbour lies in the padded window of a guarded task, so repair is available for its row as well. From
the capture on there are two cases. Either the row misses its cohort only around one strike, and then the captured word
stays supported; or some protected column of that row comes near the end of its period. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2800000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {o : ℤ} {a c t u v w : Time} {d : Bool}

theorem room_big (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) : 400000000 ≤ j.s.plan.R :=
  le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)

/-- **One short gap, or the end of the period.** -/
theorem gap_or_end (p : j.RecoveryWindow) (init : j.startBirth) (first : captures j.r j.h p.y p.u) :
    MailTime.Floor.LossBand g j p.y p.u p.v ∨ ∃ i t, Ascent p i t := by
  by_cases force : ∀ i, Core j.s i →
      (∀ t ∈ Set.Icc p.u p.v, (∀ w ∈ Set.Ico p.u t, j.belowAt p.y i w) → p.costed i t) →
      ∃ t ∈ Set.Icc p.u p.v, ¬j.belowAt p.y i t
  · exact .inr (climb p (room_big g j) first force (GTargets.every_window g j init p))
  push Not at force
  obtain ⟨i,_,paid,low⟩ := force
  left
  have cost {w : Time} (h : w ∈ Set.Icc p.u p.v) : paidAt p i w :=
    paid_of_costed p (paid w h fun z hz => low z ⟨hz.1,hz.2.le.trans h.2⟩)
  intro u du v dv lost missing
  obtain ⟨b,h,before,_⟩ := (cost du).2.2 fun m => lost m.cohort
  obtain ⟨c,k,_,after⟩ := (cost dv).2.2 fun m => missing m.cohort
  have brief := (p.close_by h k.2).2
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  rify at before after brief pos ⊢
  linarith only [before,after,brief,pos]

/-- One billion half readings pay for repair and for its look back. -/
theorem repair_time (j : Stage (Assembly.receiver.design g) g.val) :
    attribSpan j.s ≤ 1000000000*halfRead j.s ∧ 56000001*j.s.high ≤ 1000000000*halfRead j.s := by
  have size := (stages j.s).1
  have room := room_big g j
  have q : j.s.plan.R ≤ j.s.Q := Nat.le_of_dvd
    (by omega) (dvd_pow_self _ (by omega : j.s.n+2 ≠ 0))
  constructor
  · have eq : attribSpan j.s = (attribUnits:Time)*j.s.Q*j.s.high := by
      unfold attribSpan destruction tau attribUnits
      push_cast
      ring
    rw [eq,show attribUnits = 846302829 by decide]
    unfold halfRead
    rw [←mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le
  unfold halfRead
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 56000001 ≤ 1000000000*j.s.Q by omega)) zero_le

private theorem lostReserve {x : ℤ} (left : a+1000000000*halfRead j.s ≤ t+2*j.s.next.high) (right : t+3*j.s.high ≤ a+3*j.s.next.high)
    (bad : ¬Nineteen.reserve j.s j.L j.h x t) :
    ∃ w, t < w+56000001*j.s.high ∧ w ≤ t+3*j.s.high ∧ smudge j.s j.L j.h x a w := by
  unfold Nineteen.reserve at bad
  push Not at bad
  obtain ⟨w,p,q,y,loc,hit⟩ := bad
  have span := (repair_time j).2
  refine ⟨w,p,q,y,loc,⟨?_,q.trans right⟩,hit⟩
  rify at left p span ⊢; linarith only [left,p,span]

private theorem alternate {x : ℤ} (g₀ : Twenty.guarded j.r j.h x a false)
    (left : a+1000000000*halfRead j.s ≤ t+2*j.s.next.high) (right : u+3*j.s.high ≤ a+3*j.s.next.high)
    (gap : t+61000000*j.s.high ≤ u) : Nineteen.reserve j.s j.L j.h x t ∨ Nineteen.reserve j.s j.L j.h x u := by
  have l : t ≤ u := le_trans le_self_add gap
  by_contra! both
  obtain ⟨z,_,zt,bz⟩ := lostReserve left ((add_le_add_left l _).trans right) both.1
  obtain ⟨w,wu,_,bw⟩ := lostReserve (left.trans (add_le_add_left l _)) right both.2
  have near := Twenty.brief j.r j.h g₀ bw bz
  rw [Twenty.narrow,abs_lt] at near
  rw [← NNReal.coe_le_coe] at zt gap
  rw [← NNReal.coe_lt_coe] at wu
  push_cast at zt gap wu
  linarith only [near.2,zt,gap,wu,NNReal.coe_nonneg j.s.high]

private theorem paidLookback (j : Stage (Assembly.receiver.design g) g.val) :
    122000001*j.s.high ≤ (Nineteen.lookback j.s:Time) := by
  have room := room_big g j
  have q : j.s.plan.R ≤ j.s.Q := Nat.le_of_dvd
    (by have := (stages j.s).1;omega) (dvd_pow_self _ (by omega : j.s.n+2 ≠ 0))
  have k : 122000001 ≤ 2*j.s.Q := by omega
  change 122000001 * (upper j.s.plan.R j.s.n : Time) ≤ ↑(2*j.s.Q*upper j.s.plan.R j.s.n)
  exact_mod_cast Nat.mul_le_mul_right (upper j.s.plan.R j.s.n) k

/-- The chain of candidates over one short gap, for a guard whose base may be up to one period after the capture. -/
theorem stripe_from {x : ℤ} (guard : Twenty.guarded j.r j.h x a false)
    (left : a+1000000000*halfRead j.s ≤ c+2*j.s.next.high) (right : t+3*j.s.high ≤ a+3*j.s.next.high)
    (initial : candidate j.r j.h x c) (loss : MailTime.Floor.LossBand g j x c t) :
    linkedDates j.r j.h x c t := by
  have fee := paidLookback j
  intro b hb
  by_cases now : b < c+Nineteen.lookback j.s
  · exact ⟨c,le_rfl,hb.1,now,initial⟩
  have paid : c+122000001*j.s.high ≤ b := (add_le_add_right fee _).trans (le_of_not_gt now)
  obtain ⟨w,hw⟩ := exists_add_of_le (show 122000000*j.s.high ≤ b from
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (le_add_self.trans paid))
  obtain ⟨u,wu⟩ : ∃ u, w+61000000*j.s.high = u := ⟨_,rfl⟩
  have ub : u+61000000*j.s.high = b := by rw [← wu,hw]; ring
  have cw : c ≤ w := by
    rw [hw,add_comm (122000000*j.s.high) w] at paid
    refine le_of_add_le_add_right (a:=122000000*j.s.high) (le_trans (add_le_add_right ?_ _) paid)
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have wu' := le_self_add.trans wu.le
  have ub' := le_self_add.trans ub.le
  have ut := ub'.trans hb.2
  have both {p q : Time} (cp : c ≤ p) (qt : q ≤ t) (pq : p+61000000*j.s.high ≤ q) :
      (Nineteen.reserve j.s j.L j.h x p ∨ Nineteen.reserve j.s j.L j.h x q) ∧
      (cohort j.r j.h x p ∨ cohort j.r j.h x q) := by
    have order : p ≤ q := le_self_add.trans pq
    refine ⟨alternate guard (left.trans (add_le_add_left cp _)) ((add_le_add_left qt _).trans right) pq,?_⟩
    by_contra! bad
    exact pq.not_gt (loss p ⟨cp,order.trans qt⟩ q ⟨cp.trans order,qt⟩ bad.1 bad.2)
  have ⟨ra,ca⟩ := both cw ut wu.le
  have ⟨rb,cb⟩ := both (cw.trans wu') hb.2 ub.le
  have ⟨rc,cc⟩ := both cw hb.2 (wu.le.trans ub')
  have hit : ∃ p, w ≤ p ∧ p ≤ b ∧ cohort j.r j.h x p ∧ Nineteen.reserve j.s j.L j.h x p := by
    have good : (Nineteen.reserve j.s j.L j.h x w ∧ cohort j.r j.h x w) ∨
        (Nineteen.reserve j.s j.L j.h x u ∧ cohort j.r j.h x u) ∨
        (Nineteen.reserve j.s j.L j.h x b ∧ cohort j.r j.h x b) := by tauto
    rcases good with h|h|h
    · exact ⟨w,le_rfl,wu'.trans ub',h.2,h.1⟩
    · exact ⟨u,wu',ub',h.2,h.1⟩
    exact ⟨b,wu'.trans ub',le_rfl,h.2,h.1⟩
  obtain ⟨p,wp,pb,row,ok⟩ := hit
  obtain ⟨z,zp,l,stamp⟩ := Nineteen.cohort.latest (M:=j.M) row j.ground.regular
    rfl rfl rfl j.ground.tests ok
  have bound : b < z+Nineteen.lookback j.s := by
    have l' : p < z+j.s.high := l
    refine lt_of_lt_of_le ?_ (add_le_add_right fee _)
    rify at l' wp hw ⊢
    linarith only [l',wp,hw]
  rcases le_total c z with m|m
  · exact ⟨z,m,zp.trans pb,bound,stamp⟩
  exact ⟨c,le_rfl,hb.1,bound.trans_le (add_le_add_left m _),initial⟩

/-- The repair window of a visible neighbour, from one of its captures on. -/
def besideWindow (e : j.Task) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (near : Ten.nearSide j.s.next.B e.x d o) (left : e.a+1000000000*halfRead j.s ≤ c+2*j.s.next.high)
    (right : t+3*j.s.high ≤ e.a+3*j.s.next.high) (warm : 2*j.s.high < c) : j.RecoveryWindow where
  y := o
  a := e.a
  u := c
  v := t
  guarded := MailTime.Floor.guardSide g j e wide near
  early w h := by
    have span := (repair_time j).2
    have pos : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
    rify at left h span ⊢; linarith only [left,h,span,pos]
  past _ w h := by
    have span := (repair_time j).1
    rify at left h span ⊢; linarith only [left,h,span]
  stop := right
  after_start _ := warm

/-- **A word captured by a visible neighbour stays its supported word, strike or not, until that neighbour's row comes
near the end of its period.** -/
theorem word_stays (e : j.Task) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (near : Ten.nearSide j.s.next.B e.x d o) (left : e.a+1000000000*halfRead j.s ≤ c+2*j.s.next.high)
    (right : t+3*j.s.high ≤ e.a+3*j.s.next.high) (warm : 2*j.s.high < c)
    (cap : captures j.r j.h o c) (ct : c ≤ t) (life : t ≤ c+2*j.s.next.high) :
    Nineteen.supported j.r j.h o c t ∨
      ∃ i m, Ascent (besideWindow e wide near left right warm) i m := by
  rcases gap_or_end (besideWindow e wide near left right warm) init cap with h|h
  · exact .inl ⟨cap,ct,life,stripe_from (MailTime.Floor.guardSide g j e wide near) left right cap.1 h⟩
  exact .inr h

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.word_stays
