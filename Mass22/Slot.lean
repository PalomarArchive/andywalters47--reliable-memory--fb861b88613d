module

public import Mass22.Hinge

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Mass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

theorem size (j : MachineStage g) : 100000000000000000 ≤ count j.s := by
  have := Debit.broadWidth j
  unfold count
  omega

theorem beginAt (j : MachineStage g) (r : Time) (k : ℕ) :
    r+60000000*j.s.high ≤ slot j.s r k := le_self_add

theorem spacing (j : MachineStage g) (r : Time) (lt : k < n) :
    slot j.s r k+4000000000000*j.s.high ≤ slot j.s r n := by
  have le : (k:Time)+1 ≤ (n:Time) := by exact_mod_cast (show k+1 ≤ n by omega)
  unfold slot
  rw [add_assoc _ ((k:Time)*_), ← add_one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right le zero_le) _

/-- At most one sample per 10¹⁵ addresses leaves the entire
family within the first M/250 of the open gap. -/
theorem within (j : MachineStage g) (r : Time) (index : k < count j.s) :
    250*(slot j.s r k+3014000000001*j.s.high) < 250*r+halfRead j.s := by
  have fit : 1000000000000000*(k+1) ≤ j.s.Q := by
    unfold count at index
    omega
  have fee : 1000000000000000*((k:Time)+1)*j.s.high ≤ (j.s.Q:Time)*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast fit) zero_le
  have pos := Damage.positive j.s
  unfold halfRead slot
  rify at pos fee ⊢;linarith only [pos,fee]

theorem first22 (j : MachineStage g) (r : Time) (index : k < 22) :
    slot j.s r k+3014000000001*j.s.high ≤ r+87014060000001*j.s.high := by
  have cap : (k:Time)*j.s.high ≤ 21*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ 21 by omega)) zero_le
  unfold slot
  rify at cap ⊢;linarith only [cap]

theorem Record.separated (one : Record j o r k i u v) (two : Record j o r n m a b)
    (lt : k < n) : v < a := by
  have cost : slot j.s r k+3014000000001*j.s.high ≤ slot j.s r k+4000000000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact one.early.trans_le (cost.trans ((spacing j r lt).trans two.date.1))

theorem Record.start (one : Record j o r k i u v) : r+60000000*j.s.high ≤ u :=
  (beginAt j r k).trans one.date.1

theorem Record.sixteenth (one : Record j o r k i u v) : 16*v < 16*r+halfRead j.s := by
  have close := one.close
  have pos := Thrust.positive j
  rify at close pos ⊢;linarith only [close,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass.Mass
