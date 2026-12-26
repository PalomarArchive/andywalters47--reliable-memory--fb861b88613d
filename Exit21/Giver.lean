module

public import Gacs.Paper.Frontier.DuetSpineBrace

/-! The giver of a grant is unarmed at the grant input. An earlier
held exit would have that very same timer. A fresh read before the
installation cannot drain it, and every later read is braced. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk.Spine
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Cradle.Glass
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1000000
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {a u w t : Time}

theorem paid_giver (start : startRim j.s a < u)
    (early : w < u+j.s.high) (ut : u ≤ t)
    (giver : belonging j.A o x u)
    (off : (j.A.F (j.A.h x u)).dying.self = false)
    (guarded : ∀ v ∈ Set.Icc u t, Fourteen.guard j.M j.A.h x v true)
    (safe : ∀ v ∈ Set.Icc a t, belonging j.A o x v → j.PaidExit x v)
    (brace : ∀ v ∈ Set.Ico w t, ∀ _ : ∀ z ∈ Set.Icc u v, Seventeen.member j.A x z,
      braced (Seventeen.neighborsAt j.A x v)) :
    MemberRun j.A x u t := by
  have credit : 65 < j.dieLeft x u := no_announcement (j:=j) (x:=x) (a:=u) off
  refine ⟨j.ground,ut,?_,guarded⟩
  intro endAt z
  by_contra lost
  obtain ⟨r,ur,re,sw,dead,held⟩ := firstExit j.ground.regular.right j.ground.regular.finite
    (x:=x) (P:=fun d => (j.A.F d).kind = .member) z.1 giver.2 lost
  have rt := re.trans z.2
  obtain ⟨h,read,_⟩ := outgoing (j:=j) ur (guarded r ⟨ur.le,rt⟩) sw
    (fun v hv => held v hv.1 hv.2)
  have ht := read.before.trans_le rt
  have ah : a ≤ h := by
    have high : r < h+j.s.high := read.short
    have low : a+2*j.s.high < u := start
    have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    rify at high low pos ur ⊢
    linarith only [high,low,pos,ur]
  rcases le_or_gt u h with uh|before
  · have kept (v) (hv : v ∈ Set.Icc u h) : Seventeen.member j.A x v :=
      held v hv.1 (hv.2.trans_lt read.before)
    have run : MemberRun j.A x u h :=
      ⟨j.ground,uh,kept,fun _ hv => guarded _ ⟨hv.1,hv.2.trans ht.le⟩⟩
    obtain ⟨due,no⟩ := safe h ⟨ah,ht.le⟩ (stillHere run giver) read dead
    rcases le_or_gt w h with after|prior
    · exact no (brace h ⟨after,ht⟩ kept)
    have short : h < u+42*j.M.P.upper := (prior.trans early).trans_le
      (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 42)) _)
    have cost := j.depth_credit run short
    rw [due] at cost
    exact credit.not_ge cost
  have same := read.held u before.le ur
  have old : belonging j.A o x h := by
    simp only [belonging,Fifteen.baseAt,atCell] at giver ⊢
    rw [same] at giver
    exact giver
  have due := (safe h ⟨ah,ht.le⟩ old read dead).1
  unfold dieLeft at credit
  rw [same] at credit
  exact credit.not_ge (due.le.trans (by decide))

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk.Spine
