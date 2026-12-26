module

public import Basin23.Launch
public import Basin23.Pin
public import Shoal23.AgeFloor23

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

/-- Before the one identified strike all the installations in this reach are clean. -/
theorem cleanBefore (p : Slot r init) (endAt : a+20*j.s.high = r.z)
    (early : p.s.summit < r.z+2000*halfRead j.s) : j.clearBand r.o p.p.u a := by
  have fee := Stage.passage_room j.s (Assembly.receiver.room g)
  have size := Tide.large_half j
  have pos := Damage.positive j.s
  have debt := r.cost
  have hand := p.soon
  have gap : e.a+j.s.next.high < e.v := e.late
  have right : e.v ≤ e.a+2*j.s.next.high := e.soon
  have guard : j.protectedBand r.o e.a p.p.u e.v := by
    apply j.flank_watch e.wideAt r.near
    · rify at debt hand gap size pos fee ⊢
      linarith only [debt,hand,gap,size,pos,fee]
    · rify at right size pos fee ⊢
      linarith only [right,size,pos,fee]
  have room := summitRoom p
  have ae := ((le_self_add.trans endAt.le).trans (le_self_add.trans r.offset)).trans r.signal.1.le
  have mark : j.strike r.o p.p.u e.v r.x r.z := by
    refine ⟨r.reachAt,?_,le_self_add.trans (r.offset.trans (r.signal.1.le.trans le_self_add)), r.hit⟩
    rify at room early size pos ⊢
    linarith only [room,early,size,pos]
  intro w hw v lo hi h
  have mark' : j.strike r.o p.p.u e.v w v := ⟨hw,lo,hi.trans (add_le_add_left ae _),h⟩
  have clash := (j.near_hit guard mark mark').2.2
  rify at endAt clash hi pos ⊢
  linarith only [endAt,clash,hi,pos]

/-- If the summit is later than the entry date, the colony is already close
to it then. If earlier, use this bound on the summit itself. -/
theorem pivotSeed (p : Slot r init) (endAt : a+20*j.s.high = r.z)
    (early : p.s.summit < r.z+2000*halfRead j.s)
    (first : b ≤ a) (ct : b ≤ p.s.summit)
    (close : p.s.summit ≤ b+3000*halfRead j.s)
    (lo : b ≤ t+2*j.s.high) (up : t ≤ b) (here : belonging j.A r.o X t) :
    j.s.U ≤ (j.data X t).core.val.age.val+7000*j.s.Q := by
  have dry := cleanBefore p endAt early
  rw [←p.home] at dry here
  have Q := stockWidth j
  have H := Span.wide j
  have hi := Damage.positive j.s
  have pre := p.s.above
  have paid := summitRoom p
  have started : p.p.u ≤ t := by
    rify at paid close lo H hi ⊢
    linarith only [paid,close,lo,H,hi]
  have ts := up.trans ct
  have aa : members j.r j.h p.p.y t := by
    by_contra bad
    obtain ⟨s,⟨_,y,zone,_,hit⟩,rb,ur⟩ := (pre.measured t ⟨started,ts⟩).2.2 bad
    have small : j.reach p.p.y y := by
      rw [Ten.in_I] at zone
      simp only [Bool.false_eq_true,ite_false] at zone
      unfold Stage.reach;omega
    apply dry y small s _ (rb.trans (add_le_add_left (up.trans first) _)) hit
    rify at ur lo paid close H hi ⊢
    linarith only [ur,lo,paid,close,H,hi]
  have high := pre.summit
  unfold Stage.beforeEnd at high
  have run := pre.life.during started ts le_rfl
  have span : p.s.summit ≤ t + ((3002 * j.s.Q : ℕ) : Time) * j.s.high := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    change p.s.summit ≤ t+3002*halfRead j.s
    rify at close lo H hi ⊢
    linarith only [close,lo,H,hi]
  have cost := j.body_drift (n:=3002*j.s.Q) run span
    (fun u h => (pre.measured _ ⟨started.trans h.1,h.2⟩).2.1)
  change (stateRow j.r j.h p.p.y p.s.summit p.s.pivot).age.val ≤
    (stateRow j.r j.h p.p.y t p.s.pivot).age.val+2*(3002*j.s.Q)+2 at cost
  obtain ⟨i,on,rfl⟩ := Doom.aligned (j:=j) here
  change j.s.U ≤ (stateRow j.r j.h p.p.y t i).age.val+7000*j.s.Q
  have common := Nat.lt_of_succ_lt pre.core.inner.2
  have step := pitch_distance (n:=j.s.Q) aa.2.1 on _ common (by omega) (by omega)
  have back := pitch_distance (n:=j.s.Q) aa.2.1 common _ on (by omega) (by omega)
  omega

theorem basinCost (j : MachineStage g) :
    1100000000000000000000000000*halfRead j.s <
    ((7000000000000000000000000000*j.s.Q:ℕ):Time)*(j.s.low/4) := by
  have pos : 0 < (j.s.Q:Time) := by exact_mod_cast (show 0 < j.s.Q by have := stockWidth j;omega)
  have hi := Damage.positive j.s
  have fast := (limits j.s).2.2.2.2
  unfold halfRead
  push_cast
  rify at fast hi pos ⊢
  nlinarith only [mul_pos pos hi,mul_le_mul_of_nonneg_left fast pos.le]

theorem basinSeed (p : Slot r init) (early : p.s.summit < r.z+2000*halfRead j.s)
    (recent : r.z ≤ p.s.summit+1100000000000000000000000000*halfRead j.s)
    (endAt : a+20*j.s.high = r.z) :
    ∀ t y, a ≤ t+2*j.s.high → t ≤ a → belonging j.A r.o y t →
      Turn.splitAt (9000000000000000000000000000*j.s.Q) (7000*j.s.Q)
        (j.data y t).core.val.age := by
  have dry := cleanBefore p endAt early
  let b := min a p.s.summit
  have first : b ≤ a := min_le_left _ _
  have ct : b ≤ p.s.summit := min_le_right _ _
  have H := Span.wide j
  have hi := Damage.positive j.s
  have room := summitRoom p
  have close : p.s.summit ≤ b+3000*halfRead j.s := by
    rcases min_choice a p.s.summit with h|h
    · change b = a at h
      rw [h]
      rify at early endAt H hi ⊢
      linarith only [early,endAt,H,hi]
    · change b = p.s.summit at h
      exact h.ge.trans le_self_add
  have warm : p.p.u+10*j.s.high ≤ b := by
    rify at close room H hi ⊢
    linarith only [close,room,H,hi]
  have Q := stockWidth j
  have sz := Thrust.readRoom j
  let N := 7000000000000000000000000000*j.s.Q
  have small : 2*(1+N+7000*j.s.Q) < j.s.U := by unfold N; omega
  have pos : 0 < 7000*j.s.Q := by omega
  have keep := Turn.stays dry warm small pos
    (fun _ _ lo up here => Or.inr (pivotSeed p endAt early first ct close lo up here)) N le_rfl
  have span := basinCost j
  change 1100000000000000000000000000*halfRead j.s < (N:Time)*(j.s.low/4) at span
  have price : a < b+(N:Time)*(j.s.low/4) := by
    rcases min_choice a p.s.summit with h|h
    · change b = a at h
      rw [h]
      exact lt_add_of_pos_right _ (lt_of_le_of_lt zero_le span)
    · change b = p.s.summit at h
      rw [h]
      exact ((le_self_add.trans endAt.le).trans recent).trans_lt (add_lt_add_right span _)
  intro t y low up mem
  rcases keep t y up (first.trans low) (up.trans_lt price) mem with l|h
  · left; unfold N at l; omega
  · right; omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
