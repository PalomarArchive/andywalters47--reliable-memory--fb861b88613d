module

public import Crest23.Charge

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.FirstBlock
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1800000
variable {p : Design} {e : ℝ} {j : Stage p e} {o x : ℤ}
    {a b t w u v base : Time} (r : j.Intact o a b) (fund : Gap15.funded j.s)
include r fund

/-- A consulted column enters the induction only at the physical read.
The predecessor and the linked read both have strictly earlier dates. -/
theorem carry (late : EarlyStrip.margin j a < v) (hi : v ≤ b)
    (sw : switch j.h x v) (now : j.priorCell o a ⟨x,v⟩)
    (large : high j a x v) (seen : Entry j o (EarlyStrip.margin j a) base x v) :
    splitBalance j.r j.h (bill j o (EarlyStrip.margin j a) base v) ⟨x,v⟩ (j.calls x v) := by
  obtain ⟨n,rfl⟩ := switches_integer j.gridline sw
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have pos : (0:Time) < n := zero_le.trans_lt late
    obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite pos sw
    obtain ⟨here,lag,paid⟩ := j.late_prior r.dry (EarlyStrip.deep late) hi now.1 next
    obtain ⟨_,g⟩ := j.clear_view r.dry _ _ (EarlyStrip.deep late) hi now.1 n le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
    obtain ⟨u,wu,un,lim,_,hit⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite stamp next here g
    have early : u < n := (lt_add_of_pos_right _ (by
      have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le un
    have act := j.physical _ _ _ hit
    obtain ⟨old,large'⟩ := high_call r fund late hi stamp next lag wu.le un act now large
    have begun : a ≤ w := le_self_add.trans paid.le
    have frozen := j.cohort_cold r.dry r.safe r.held (EarlyStrip.old late lag)
      (next.1.le.trans hi) old.1
    obtain ⟨s,S,sn,book,quote⟩ := seen
    rcases le_or_gt w s with ws|past
    · have bound : j.calls x n ≤ 134 :=
        (march_range _).2.trans (show p₁+1 ≤ 134 by decide)
      have close := lag.trans (add_le_add_left ws _)
      rcases sn.eq_or_lt with eqs|st
      · subst s
        exact discount book quote le_rfl close bound le_rfl rfl
      have same := throughout j.ground.regular.right next ws st
      obtain ⟨_,_,level,loc⟩ := j.data_eq same 0
      have step := cold_price next wu.le un act now old frozen begun
      exact discount book quote sn close bound (level.le.trans step.1) (loc.trans step.2)
    let m := EarlyStrip.margin j a
    have before : m < w := book.start.trans_lt past
    have prev (y : ℤ) (v : Time) (start : m < v) (short : v < n)
        (h : switch j.h y v) (p : j.priorCell o a ⟨y,v⟩) (l : high j a y v)
        (enrolled : Entry j o m base y v) :
        splitBalance j.r j.h (bill j o m base v) ⟨y,v⟩ (j.calls y v) := by
      obtain ⟨l₀,rfl⟩ := switches_integer j.gridline h
      exact ih l₀ (by exact_mod_cast short) start (short.le.trans hi) h p l enrolled
    have prevPay := prev x w before next.1 stamp old large' ⟨s,S,past.le,book,quote⟩
    have price : splitBalance j.r j.h (bill j o m base n) ⟨x,w⟩ (j.calls x w) :=
      prevPay.trans (monotone before.le next.1.le)
    have read (y : ℤ) (block : DelayLink j.r j.h ⟨y,u⟩ ⟨x,w⟩ 0 0)
        (live : DelayLink j.r j.h ⟨y,u⟩ ⟨x,n⟩ 0 0) (p : j.priorCell o a ⟨y,u⟩) :
        splitBalance j.r j.h (bill j o m base n) ⟨y,u⟩ 0 := by
      obtain ⟨t,F,tw,h,priceEq⟩ := largest (o:=o) (base:=base) before.le
      have q : splitBalance j.r j.h (dueAt j base F) ⟨x,w⟩ (j.calls x w) := by
        rw [←priceEq];exact prevPay
      have enters := actual_block h tw q wu.le (early.le.trans lag) block p.1
      have paidRead := consult r (early.le.trans hi) p (high_link large un live) enters
        (fun v start done => prev y v start (done.trans_lt early))
      exact paidRead.trans (monotone (before.le.trans wu.le) early.le)
    by_cases pre : (headAt j.r j.h ⟨x,w⟩).age.val < j.s.U-1
    · exact j.block_move next lag wu.le un lim.le act now old price frozen read begun pre
    have cap : (headAt j.r j.h ⟨x,w⟩).age.val < j.s.U := Fin.isLt _
    have top : (headAt j.r j.h ⟨x,w⟩).age.val = j.s.U-1 := by omega
    have atU : u ∈ Set.Icc a b := ⟨begun.trans wu.le,early.le.trans hi⟩
    have ok : guard j.M j.h x u true := by
      obtain ⟨i,on,rfl⟩ := j.in_pitch old.1 (old.2.1.body pre)
      exact r.safe i on u atU
    exact j.block_cut next lag wu.le un lim.le act (r.held u atU) ok now old price frozen read begun top

theorem price_bound (hi : v ≤ b) (now : j.priorCell o a ⟨x,v⟩)
    (large : high j a x v) (seen : Entry j o (EarlyStrip.margin j a) base x v) :
    v ≤ base+5120*halfRead j.s := by
  have paid := consult r hi now large seen (fun _ l h => carry r fund l (h.trans hi))
  exact le_self_add.trans (paid.trans (bounded ..))

end
end Gacs.Paper.Frontier.Stage.FirstBlock
