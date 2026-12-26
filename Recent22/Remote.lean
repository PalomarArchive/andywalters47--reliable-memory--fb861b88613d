module

public import Recent22.Across
public import Recent22.Prefix
public import Recent22.Rollback

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recent
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}

namespace Route
variable (route : Route j e c X z x b)
include route

theorem remote (on : i < j.s.Q) (safe : 30*(j.s.B:ℤ) ≤ |X-pitch j e.x i|)
    (lo : c ≤ d) (up : d ≤ b) (old : Stock j e.x (pitch j e.x i) d 72180) :
    c+1000000000*halfRead j.s < d := by
  by_contra! bound
  have low := route.earlyFloor.le
  rw [show 4*j.s.high = 2*j.s.high+2*j.s.high by ring] at low
  obtain ⟨l,eq⟩ := exists_add_of_le (le_add_self.trans low)
  rw [add_comm] at eq
  have ready := le_of_add_le_add_right (low.trans eq.le)
  have quiet := route.cluster.columns eq.symm le_rfl i on safe
  have limit : d ≤ c+(200:Time)*stride j.s := by
    unfold stride
    rw [show (200:Time)*(5000000*halfRead j.s) = 1000000000*halfRead j.s by ring]
    exact bound
  have charge : 72180+200*stepCost j.s ≤ 201*stepCost j.s := by
    have := stockWidth j
    unfold stepCost
    omega
  have prior := Glass.Barrier.rewind quiet ready eq.symm 200 old charge
    lo (up.trans route.owner.2.1) (by simpa using limit)
  exact prior.old.former (route.last.stamp.1.2.2.2 i on).2

theorem remoteStock (on : i < j.s.Q) (safe : 30*(j.s.B:ℤ) ≤ |X-pitch j e.x i|)
    (past : c+900000000*halfRead j.s ≤ p)
    (pd : p ≤ d) (db : d ≤ b) (date : p+600*halfRead j.s = b)
    (old : Stock j e.x (pitch j e.x i) d 72180) :
    Twelve.colony (pitch j e.x i) (atCell j.A ⟨pitch j e.x i,p⟩).toHead = e.x ∧
    Mature (atCell j.A ⟨pitch j e.x i,p⟩) (768*j.s.Q) := by
  have size := Glass.Barrier.huge j
  have pos := Damage.positive j.s
  have low : c+2*j.s.high ≤ p := by
    rify at size pos past ⊢;linarith only [size,pos,past]
  obtain ⟨u,pad⟩ := exists_add_of_le (le_add_self.trans low)
  rw [add_comm] at pad
  have cu := le_of_add_le_add_right (low.trans pad.le)
  have floor := (mul_le_mul_of_nonneg_right
    (by norm_num : (2:Time) ≤ 4) zero_le).trans (route.earlyFloor.le.trans cu)
  have clear := (route.cluster.columns pad.symm (le_self_add.trans low) i on safe).inside
    le_rfl (db.trans route.owner.2.1)
  exact rollbackStock j d (j.quiet_column clear floor)
    (fun _ when => j.quiet_see clear floor when.1 when.2) pad.symm pd
    (db.trans date.ge) old.home old.old

theorem preWindow (past : c+900000000*halfRead j.s ≤ p)
    (stop : p ≤ e.v) (fee : p+20*j.s.high ≤ z) :
    ReturnWindow j e.x (c+900000000*halfRead j.s) p := by
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  have low := route.earlyFloor.le
  rw [show 4*j.s.high = 2*j.s.high+2*j.s.high by ring] at low
  obtain ⟨l,eq⟩ := exists_add_of_le (le_add_self.trans low)
  rw [add_comm] at eq
  have span : attribSpan j.s = 846302829*halfRead j.s := by
    have cost : attribSpan j.s = (attribUnits:Time)*j.s.Q*j.s.high := by
      unfold attribSpan destruction tau attribUnits
      push_cast
      ring
    rw [cost,show attribUnits=846302829 by decide]
    unfold halfRead
    push_cast
    ring
  have broken : BrokenRow j e.x l (c+900000000*halfRead j.s) p := by
    refine ⟨(route.cluster.pre stop fee).dry eq.symm le_rfl,?_,
      route.noMark le_self_add (past.trans stop) ?_⟩
    · rw [span]
      rify at size eq pos ⊢;linarith only [size,eq,pos]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact broken.window

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Recent
