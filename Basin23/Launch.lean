module

public import Soundings23.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage Stage.Doom Stage.Ballot
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {r : Row j e} {b d t a : Time} {X : ℤ}

/-- The latest protected capture cannot have reached the high age in its first 10¹²β. -/
theorem summitRoom (p : Slot r init) :
    p.p.u + 1000000000000 * halfRead j.s ≤ p.s.summit := by
  by_contra! fast
  have pre := p.s.above
  have H := stockWidth j
  have R := Thrust.readRoom j
  have lo : (stateRow j.r j.h p.p.y p.p.u p.s.pivot).age.val + 4223 ≤ j.s.Q := pre.start
  have hi := pre.summit
  unfold Stage.beforeEnd at hi
  have span : p.s.summit ≤ p.p.u + ((1000000000000 * j.s.Q : ℕ) : Time) * j.s.high := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact fast.le
  have cost := j.body_drift (n:=1000000000000*j.s.Q) pre.life span
    (fun u h => (pre.measured u h).2.1)
  change (stateRow j.r j.h p.p.y p.s.summit p.s.pivot).age.val ≤
    (stateRow j.r j.h p.p.y p.p.u p.s.pivot).age.val+2*(1000000000000*j.s.Q)+2 at cost
  omega

/-- At the last captured launch a long-preexisting holder puts the summit
within 1.1·10²⁷β of the strike. No assertion about a different task's launch. -/
theorem summitNear (init : j.startBirth) (r : Row j e) (old : Prior r) (p : Slot r init)
    (latest : ∀ t, t ≤ r.T → captures j.r j.h r.o t → t ≤ p.p.u) :
    r.z ≤ p.s.summit+1100000000000000000000000000*halfRead j.s := by
  by_contra! far
  obtain ⟨X,b,owner,early⟩ := old
  obtain ⟨d,c,E,t,dry,pay,ce,eq,_,pre,post,stamp,linked⟩ :=
    Recent.anteStamp init r.near r.reachAt r.hit r.cost r.offset r.signal.1 r.mem owner early
  have zT := le_self_add.trans r.offset
  have tT := (le_self_add.trans pre).trans zT
  have Et : E ≤ t := le_self_add.trans eq.le
  have cp := latest c (ce.le.trans (Et.trans tT)) stamp
  have hi := Damage.positive j.s
  have bp := Thrust.positive j
  have off : (Nineteen.lookback j.s:Time) = 2*halfRead j.s := by
    unfold Nineteen.lookback halfRead Level.high
    push_cast
    ring
  have on : 0 < j.s.Q := by have := stockWidth j; omega
  have bc : b ≤ c := by
    by_contra! cb
    have bE : b ≤ E := by
      rify at eq post early bp ⊢
      linarith only [eq, post, early, bp]
    let q := max c (b-halfRead j.s)
    have cq : c ≤ q := le_max_left _ _
    have qb : q < b := by
      apply max_lt cb
      by_cases vb : halfRead j.s ≤ b
      · have qe := tsub_add_cancel_of_le vb
        rify at qe bp ⊢
        linarith only [qe,bp]
      · rw [tsub_eq_zero_of_le (le_of_not_ge vb)]
        exact lt_of_le_of_lt zero_le cb
    have bq : b ≤ q + halfRead j.s := tsub_le_iff_right.mp (le_max_right _ _)
    obtain ⟨l,_,lq,ql,cand⟩ := linked q ⟨cq,qb.le.trans bE⟩
    rw [off] at ql
    apply owner.1.2 _ _ (lq.trans_lt qb) _ (Sprout.stamped cand.2.2 on)
    rw [mul_assoc]
    change b ≤ l + 600*halfRead j.s
    rify at ql bq bp ⊢
    linarith only [bq,ql,bp]
  obtain ⟨w,_,wE,Ew,h⟩ := linked E ⟨ce.le,le_rfl⟩
  rw [off] at Ew
  have wt := wE.trans Et
  have wT := wt.trans tT
  have paid : j.clearBand p.p.y (p.p.u+18*j.s.high) w := by
    rw [p.home]
    intro y small r' l u
    apply dry y small r' _ (u.trans (add_le_add_left wt _))
    rify at l pay cp hi ⊢
    linarith only [l,pay,cp,hi]
  have life : belonging j.A p.p.y (Splice.pitch j r.o 0) w := by
    rw [p.home]
    exact Sprout.stamped h.2.2 on
  have room := summitRoom p
  have rise : p.p.u+2000*halfRead j.s ≤ p.s.summit := by
    rify at room bp ⊢
    linarith only [room,bp]
  have bound := Thrust.summitPrice (z:=p.p.u) init p.p p.s le_self_add rise paid life
    (by
      rw [p.home]
      intro t l u ht
      have q := latest t ((le_self_add.trans u).trans wT) ht
      rify at q hi l
      linarith only [q,hi,l])
    (by
      rw [p.home]
      intro Y v hh
      have vb := owner.2.2 Y v (hh.2.1.trans wT) hh.1
      rify at vb bc cp hi ⊢
      linarith only [vb,bc,cp,hi])
  rify at far bound Ew eq post bp
  linarith only [far,bound,Ew,eq,post,bp]

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
