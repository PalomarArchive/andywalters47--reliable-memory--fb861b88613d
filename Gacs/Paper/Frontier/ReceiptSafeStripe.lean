module

public import Gacs.Paper.Frontier.ReceiptSafeStripeGoal

/-! §§19.5 and 20.7. Two reserves separated by 61 million H
cannot both be contaminated under the direct guard of the donor. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
open Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 3800
variable {s : Level} {L A : SelfOrg.Layer} {r : Reader s L A} {h : History ℤ L.S}
    {x : ℤ} {a b t u v c w : Time}
private theorem lostReserve (room : 400000000 ≤ s.plan.R)
    (left : a ≤ t) (right : t ≤ a+2*s.next.high)
    (bad : ¬Nineteen.reserve s L h x t) :
    ∃ w, t < w+56000001*s.high ∧ w ≤ t+3*s.high ∧ smudge s L h x a w := by
  unfold Nineteen.reserve at bad
  push Not at bad
  obtain ⟨w,p,q,y,loc,hit⟩ := bad
  have span : 56000001*s.high ≤ s.next.high :=
    le_trans le_add_self (anchor_room s room)
  have fee : 3*s.high ≤ s.next.high := le_trans
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 56000001) zero_le) span
  refine ⟨w,p,q,y,loc,⟨(left.trans_lt p).trans_le (add_le_add_right ?_ _),
    q.trans ((add_le_add right fee).trans ?_)⟩,hit⟩
  · exact span.trans (by rw [two_mul]; exact le_self_add)
  rw [add_assoc,←add_one_mul]
  norm_num

private theorem alternate (g : Twenty.guarded r h x a false) (room : 400000000 ≤ s.plan.R)
    (left : a ≤ t) (right : u ≤ a+2*s.next.high)
    (gap : t+61000000*s.high ≤ u) :
    Nineteen.reserve s L h x t ∨ Nineteen.reserve s L h x u := by
  have l : t ≤ u := le_trans le_self_add gap
  by_contra! both
  obtain ⟨z,_,zt,bz⟩ := lostReserve room left (l.trans right) both.1
  obtain ⟨w,wu,_,bw⟩ := lostReserve room (left.trans l) right both.2
  have near := Twenty.brief r h g bw bz
  rw [Twenty.narrow,abs_lt] at near
  rw [← NNReal.coe_le_coe] at zt gap
  rw [← NNReal.coe_lt_coe] at wu
  push_cast at zt gap wu
  linarith only [near.2,zt,gap,wu,NNReal.coe_nonneg s.high]

variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)

private theorem paidLookback (s : Level) (room : 400000000 ≤ s.plan.R) :
    122000001*s.high ≤ (Nineteen.lookback s:Time) := by
  have q : s.plan.R ≤ s.Q := Nat.le_of_dvd
    (by have := (stages s).1;omega) (dvd_pow_self _ (by omega : s.n+2 ≠ 0))
  have k : 122000001 ≤ 2*s.Q := by omega
  change 122000001 * (upper s.plan.R s.n : Time) ≤ ↑(2*s.Q*upper s.plan.R s.n)
  exact_mod_cast Nat.mul_le_mul_right (upper s.plan.R s.n) k

private theorem stripe {x : ℤ} (guard : Twenty.guarded j.r j.h x a false)
    (left : a ≤ c) (right : t ≤ a+2*j.s.next.high)
    (initial : candidate j.r j.h x c) (loss : LossBand g j x c t) :
    linkedDates j.r j.h x c t := by
  have room : 400000000 ≤ j.s.plan.R :=
    le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have fee := paidLookback j.s room
  intro b hb
  by_cases now : b < c+Nineteen.lookback j.s
  · exact ⟨c,le_rfl,hb.1,now,initial⟩
  have paid : c+122000001*j.s.high ≤ b :=
    (add_le_add_right fee _).trans (le_of_not_gt now)
  let k := 61000000*j.s.high
  have two : k+k ≤ 122000001*j.s.high := by
    unfold k
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have room2 : c+(k+k) ≤ b := (add_le_add_right two _).trans paid
  have cover : k+k ≤ b := le_add_self.trans room2
  obtain ⟨u,hu⟩ := exists_add_of_le (le_self_add.trans cover : k ≤ b)
  have ku : k ≤ u := by rw [hu] at cover; exact le_of_add_le_add_left cover
  obtain ⟨w,hw⟩ := exists_add_of_le ku
  have wu : w+k = u := by rw [add_comm];exact hw.symm
  have ub : u+k = b := by rw [add_comm];exact hu.symm
  have wu' := le_self_add.trans wu.le
  have ub' := le_self_add.trans ub.le
  have cw : c ≤ w := by
    rw [←ub,←wu,add_assoc] at room2
    exact le_of_add_le_add_right room2
  have cu := cw.trans wu'
  have ut := ub'.trans hb.2
  have wt := wu'.trans ut
  let R (q : Time) := Nineteen.reserve j.s j.L j.h x q
  let C (q : Time) := cohort j.r j.h x q
  have both {p q : Time} (cp : c ≤ p) (qt : q ≤ t) (pq : p+k ≤ q) :
      (R p ∨ R q) ∧ (C p ∨ C q) := by
    have order : p ≤ q := le_self_add.trans pq
    refine ⟨alternate guard room (left.trans cp) (qt.trans right) pq,?_⟩
    by_contra! bad
    exact pq.not_gt (loss p ⟨cp,order.trans qt⟩ q ⟨cp.trans order,qt⟩ bad.1 bad.2)
  have ⟨ra,ca⟩ := both cw ut wu.le
  have ⟨rb,cb⟩ := both cu hb.2 ub.le
  have ⟨rc,cc⟩ := both cw hb.2 (wu.le.trans ub')
  have good : (R w ∧ C w) ∨ (R u ∧ C u) ∨ (R b ∧ C b) := by tauto
  have hit : ∃ p, w ≤ p ∧ p ≤ b ∧ C p ∧ R p := by
    rcases good with h|h|h
    · exact ⟨w,le_rfl,wu'.trans ub',h.2,h.1⟩
    · exact ⟨u,wu',ub',h.2,h.1⟩
    exact ⟨b,wu'.trans ub',le_rfl,h.2,h.1⟩
  obtain ⟨p,wp,pb,row,ok⟩ := hit
  obtain ⟨z,zp,l,stamp⟩ := Nineteen.cohort.latest (M:=j.M) row j.ground.regular
    rfl rfl rfl j.ground.tests ok
  have bound : b < z+Nineteen.lookback j.s := by
    have back : j.s.high+k+k ≤ (Nineteen.lookback j.s:Time) := by
      unfold k
      rw [←one_add_mul,←add_mul]
      exact (mul_le_mul_of_nonneg_right (by norm_num : (1:Time)+61000000+61000000 ≤ 122000001)
        zero_le).trans fee
    rw [←ub,←wu]
    refine (add_lt_add_left (add_lt_add_left (wp.trans_lt l) k) k).trans_le ?_
    rw [add_assoc z,add_assoc z]
    exact add_le_add_right back _
  rcases le_total c z with m|m
  · exact ⟨z,m,zp.trans pb,bound,stamp⟩
  exact ⟨c,le_rfl,hb.1,bound.trans_le (add_le_add_left m _),initial⟩

private theorem retains (d : discrete h) (start : captures r h x c)
    (span : linkedDates r h x c t) (safe : t ≤ c+2*s.next.high)
    (phase : ∀ z ∈ Set.Ioc c t, candidate r h x z → members r h x z →
          ¬highRow r h x z)
    (here : w ∈ Set.Icc c t) : ∃ z, Nineteen.last r h x z w ∧ currentWord r h x c z := by
  obtain ⟨b,cb,bw,wait,good⟩ := span w here
  obtain ⟨i,rfl⟩ := grid_candidate r h x d good
  have iok : i ∈ choices r h x ⌊w⌋₊ := (in_choices ..).mpr ⟨bw,wait,good⟩
  let pick : (choices r h x ⌊w⌋₊).Nonempty := ⟨i,iok⟩
  let z : Time := (choices r h x ⌊w⌋₊).max' pick
  have current : Nineteen.last r h x z w := Nineteen.latest r h x d w pick
  have cz : c ≤ z := cb.trans (Nat.cast_le.mpr (Finset.le_max' _ _ iok))
  have zt := current.1.trans here.2
  refine ⟨z,current,⟨start,cz,zt.trans safe,fun u hu => span u ⟨hu.1,hu.2.trans zt⟩⟩,?_⟩
  intro u cu other
  have ut := other.2.1.trans zt
  obtain ⟨b,low,high,_,k,row,full⟩ := another_capture d start other.1 cu
    (fun m hm => span m ⟨hm.1,hm.2.trans ut⟩)
  exact phase b ⟨low,high.le.trans ut⟩ k row full

theorem safeStripe : SpanGoal := by
  intro g j e d y c t init wide near enter _ stop start loss
  have guard := guardSide g j e wide near
  have endAt : t ≤ e.a+2*j.s.next.high := stop.trans e.event.2.2.2
  have link := stripe g j guard enter endAt start.1 loss
  refine ⟨link,?_⟩
  intro phase w here
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room g) init)
  obtain ⟨z,last,word⟩ := retains j.gridline start link
    (endAt.trans (add_le_add_left enter _)) phase here
  have il : 0 < (Nineteen.lookback j.s:Time) := by
    have small := (stages j.s).1
    have pos : 0 < j.s.Q := by omega
    have high := (scales_pos j.s.plan.large j.s.n).2.2
    unfold Nineteen.lookback
    positivity
  have ok := Twenty.read_prior j.r j.h safe guard (enter.trans here.1)
    (here.2.trans endAt) w le_rfl (lt_add_of_pos_right _ il)
  exact (Nineteen.at_last j.r j.h j.gridline last ok.1 ok.2).trans (retained_at j.gridline word)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
