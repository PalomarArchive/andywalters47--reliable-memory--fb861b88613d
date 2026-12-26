module

public import Cone22.Route

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Cone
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
theorem unitColumn (mid : Stage.inside j.s i 1)
    (safe : j.cleanStrip o i 1 c t)
    (start : c+2*j.s.high ≤ v) (stop : w ≤ t) :
    Seventeen.Locus.Column j.A (pitch j o i) v w ∧
      ∀ u ∈ Set.Icc v w, viewed j.A (pitch j o i) u := by
  have floor : 2*j.s.high ≤ v := le_add_self.trans start
  have clearAt (k : ℕ) (one : i-k+(k-i) ≤ 1) (y : Time) (range : y ∈ Set.Icc v w) :
      viewed j.A (pitch j o k) y := by
    intro u before seen
    change y < u+j.s.high at seen
    have late : j.s.high < u := lt_of_add_lt_add_right
      ((two_mul j.s.high).symm.le.trans_lt ((floor.trans range.1).trans_lt seen))
    have near : Stage.around i 1 k := by unfold Stage.around;omega
    have since : c ≤ u := by
      have pos := Damage.positive j.s
      have low := range.1
      rify at pos start seen low ⊢;linarith only [pos,start,seen,low]
    have guard := safe k near u ⟨since,before.trans (range.2.trans stop)⟩
    exact ⟨⟨fun _ small => (late.not_ge small).elim,fun _ => guard⟩,guard⟩
  have left : 0 < i := lt_of_le_of_lt (Nat.zero_le _) mid.1
  refine ⟨⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩,clearAt i (by omega)⟩
  · exact (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans floor
  · intro y range _
    exact clearAt i (by omega) y ⟨range.1.le,range.2⟩ y le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  · intro side y range
    cases side
    · cases i with
      | zero => omega
      | succ l =>
        rw [(j.pitch_next o l).2]
        exact clearAt _ (by omega) y range
    rw [(j.pitch_next o i).1]
    exact clearAt _ (by omega) y range



namespace Route
variable (route : Route j e c X z x b)
include route

theorem arrivalColumn (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v)
    (on : k < j.s.Q) (start : c+10*j.s.high ≤ a) (span : h ≤ a+reachSpan j.s)
    (cone : arrives j.s i k h e.v) :
    Seventeen.Locus.Column j.A (pitch j e.x k) a h ∧
      ∀ v ∈ Set.Icc a h, viewed j.A (pitch j e.x k) v := by
  by_cases covered : Stage.around i 999999999999999 k
  · have inside : Stage.inside j.s k 1 := by
      unfold Stage.inside at mid ⊢;unfold Stage.around at covered;omega
    have area : j.cleanStrip e.x k 1 c e.v := fun l near =>
      safe l (by unfold Stage.around at covered near ⊢;omega)
    exact unitColumn inside area ((add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (2:Time) ≤ 10) zero_le) _).trans start) cone.date
  have fee := Impact.widePrice j covered (by unfold Stage.around;omega) route.horizon cone
  exact (route.prePaid start cone.date fee span).check k on _ (by simp)

theorem visible (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v)
    (on : k < j.s.Q) (start : c+10*j.s.high ≤ h)
    (cone : arrives j.s i k h e.v) : viewed j.A (pitch j e.x k) h :=
  (route.arrivalColumn mid safe on start le_self_add cone).2 h ⟨le_rfl,le_rfl⟩

theorem origin (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v) (on : i < j.s.Q) :
    ∃ k < j.s.Q, ∃ u r, b ≤ u ∧ arrives j.s i k u e.v ∧ r < u ∧ u < r+j.s.high ∧
      TerminalRead j e.x (pitch j e.x k) r u := by
  have floor : 3*j.s.high ≤ b :=
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans
      (route.earlyFloor.le.trans route.late.le)
  refine terminal floor route.owner.1 route.owner.2.1 on (Sprout.stamped (Route.now e) on) ?_
  intro k site h bh near _
  have gap := route.gap
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  apply route.visible mid safe site _ near
  rify at gap pos size bh ⊢;linarith only [gap,pos,size,bh]

end Route
end
end Gacs.Paper.Frontier.Cradle.Glass.Cone
