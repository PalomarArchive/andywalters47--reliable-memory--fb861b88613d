module

public import Span22.Labels

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Span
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
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom
open Spine

open Shoulder (Pick)
open Spine.Passage.Chain


/-- Each slot leaves a genuine gap after the longest possible read.
The first slot has already paid the two-wing temperature margin. -/
def slot (s : Level) (w : Time) (k : ℕ) :=
  w+20000000000*s.high+(k:Time)*(4000000000000*s.high)

theorem cost_eq (s : Level) : BreakCost s = 10000000000000*halfRead s := by
  unfold BreakCost bridgeLimit halfRead
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

theorem long_eq (s : Level) : (Long.cost s:Time)*s.high = 1000000000000000*halfRead s := by
  unfold Long.cost halfRead
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

theorem wide (j : MachineStage g) : 160000000000000000*j.s.high ≤ halfRead j.s :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast stockWidth j) zero_le

theorem within (j : MachineStage g) (bound : k ≤ 2*j.s.Q) :
    slot j.s w k ≤ w+BreakCost j.s := by
  have scale : (k:Time)*j.s.high ≤ (2*(j.s.Q:Time))*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast bound) zero_le
  rw [mul_assoc 2] at scale
  change _ ≤ 2*halfRead j.s at scale
  have size := wide j
  have pos := Damage.positive j.s
  unfold slot
  rw [cost_eq]
  rify at scale size pos ⊢
  linarith only [scale,size,pos]

theorem spacing (j : MachineStage g) (lt : k < n) :
    slot j.s w k + 4000000000000*j.s.high ≤ slot j.s w n := by
  have le : (k:Time)+1 ≤ (n:Time) := by exact_mod_cast (show k+1 ≤ n by omega)
  unfold slot
  rw [add_assoc _ ((k:Time)*_), ← add_one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right le zero_le) _

structure Record (j : MachineStage g) (o : ℤ) (w : Time) (k i : ℕ) (u v : Time) : Prop where
  bound : k ≤ 2*j.s.Q
  date : u ∈ Set.Icc (slot j.s w k) (slot j.s w k+terminalSpan j.s)
  event : Debit.Loss j o i u v

theorem Record.early (one : Record j o w k i u v) :
    w+20000000000*j.s.high ≤ v :=
  le_self_add.trans (one.date.1.trans one.event.read.before.le)

theorem Record.late (one : Record j o w k i u v) (room : w+2*BreakCost j.s ≤ t) :
    u+100000000000000*j.s.high ≤ t := by
  have last : u ≤ w+BreakCost j.s + 3014000000000*j.s.high :=
    one.date.2.trans (add_le_add_left (within j one.bound) _)
  have size := wide j
  have pos := Damage.positive j.s
  rw [cost_eq] at last room
  rify at size pos room last ⊢
  linarith only [size,pos,room,last]

theorem Record.long (one : Record j o w k i u v) (prior : w ≤ l) :
    u ≤ l+(Long.cost j.s:Time)*j.s.high := by
  have last : u ≤ w+BreakCost j.s + 3014000000000*j.s.high :=
    one.date.2.trans (add_le_add_left (within j one.bound) _)
  have size := wide j
  have pos := Damage.positive j.s
  rw [cost_eq] at last
  rw [long_eq]
  rify at size pos prior last ⊢
  linarith only [size,pos,prior,last]

theorem Record.separated (one : Record j o w k i u v) (two : Record j o w n i a b)
    (lt : k < n) : v ≤ a := by
  have short : v < u+j.s.high := one.event.read.short
  have last : u ≤ slot j.s w k+3014000000000*j.s.high := one.date.2
  apply le_trans _ ((spacing j lt).trans two.date.1)
  have pos := Damage.positive j.s
  rify at short pos last ⊢
  linarith only [short,pos,last]

theorem Record.close (one : Record j o w k i u v) (two : Record j o w n i a b)
    (same : chunk j.s k = chunk j.s n) : 8*a ≤ 8*v+halfRead j.s := by
  have gap := chunk_near same
  have scale : ((n:Time)*100000000000000)*j.s.high ≤
      ((k:Time)*100000000000000+(j.s.Q:Time))*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast gap.le) zero_le
  have size := wide j
  have pos := Damage.positive j.s
  have first := one.date.1.trans one.event.read.before.le
  have last := two.date.2
  unfold slot at first last
  unfold terminalSpan at last
  unfold halfRead at size ⊢
  rify at scale first last size pos ⊢
  linarith only [scale,first,last,size,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass.Span
