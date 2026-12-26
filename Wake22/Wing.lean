module

public import Wake22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Shoulder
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



variable {e : j.New}
namespace WingReceipt
theorem seen (r : Route j e c X z x b)
    (close : 16*z ≤ 16*b+halfRead j.s) (k : ℕ) (on : k < j.s.Q) {D : Bool}
    (side : sector j.s e.x (pitch j e.x k) D)
    (lo : b+1202*halfRead j.s ≤ a) (room : a+4000000000*j.s.high ≤ e.v) :
    ∃ u, a < u ∧ u ≤ a+4000000000*j.s.high ∧ belonging j.A e.x (pitch j e.x k) u := by
  have wide := Blank.room j
  have pos := Damage.positive j.s
  have cut : z+50*j.s.high ≤ a := by
    rify at wide lo close pos ⊢
    linarith only [wide,lo,close,pos,NNReal.coe_nonneg b]
  have floor : 4*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 50) zero_le).trans (le_add_self.trans cut)
  have dry := r.coverage cut (v:=e.v) le_rfl
  have spent : Spent (g:=g) j e.x a e.v :=
    fun _ date _ h m => r.noLate close (lo.trans date.1) date.2 h m
  have slices : Slices j.A e.x (pitch j e.x k) D a e.v := surveyOfCoverage dry floor spent on side
  exact slices.earlier (j.slice_bound (Sprout.funds j)) (Sprout.stamped e.cap.1.2.2 on) le_rfl room

end WingReceipt
end
end Gacs.Paper.Frontier.Cradle.Glass.Shoulder
