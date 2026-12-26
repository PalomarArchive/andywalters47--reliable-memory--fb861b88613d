module

public import Blank22.Later

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Blank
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
open Cone

namespace Later
variable (route : Later j e c X z x b)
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

theorem rollback (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v)
    (on : k < j.s.Q) (cone : arrives j.s i k u e.v)
    (ru : r < u) (read : TerminalRead j e.x (pitch j e.x k) r u)
    (start : c+12*j.s.high ≤ p) (date : p+50*halfRead j.s = r) :
    Stock j e.x (pitch j e.x k) p (768*j.s.Q) := by
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  obtain ⟨d,eq⟩ := exists_add_of_le (show 2*j.s.high ≤ p from
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 12) zero_le).trans
      (le_add_self.trans start))
  rw [add_comm] at eq
  have ready : c+10*j.s.high ≤ d := by
    rify at start eq ⊢;linarith only [start,eq]
  have span : r ≤ d+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    rify at pos size date eq ⊢;linarith only [pos,size,date,eq]
  obtain ⟨col,see⟩ := route.arrivalColumn mid safe on ready span (cone.earlier ru.le)
  have bud : r ≤ p+600*halfRead j.s := date.ge.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have old := read.stock
  have prev := Recent.rollbackStock j r col see eq.symm (le_self_add.trans date.le) bud read.base
    ⟨old.live,old.former,old.age.trans (Nat.add_le_add_left (by decide) _)⟩
  exact ⟨prev.1,prev.2⟩

end Later

end
end Gacs.Paper.Frontier.Cradle.Glass.Blank
