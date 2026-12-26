module

public import Blackout22.Label

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Blackout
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

/-- Consecutive slots are separated by more than one full dwell. -/
def slot (s : Level) (w : Time) (k : ℕ) :=
  w+20000000000*s.high+(k:Time)*(30000000000000*s.high)

def Vacant (j : MachineStage g) (o : ℤ) (w E : Time) : Prop :=
  ¬ ∃ x u v, u ∈ Set.Icc w E ∧ ExceptionalExit j o x u v

theorem paid (clear : Vacant j o w E) (date : u ∈ Set.Icc w E)
    (here : belonging j.A o x u) : j.PaidExit x u := by
  intro t read gone
  by_contra unpaid
  obtain ⟨ending,doomed⟩ := (Stage.exit_kind (j:=j) (x:=x) (u:=u) here.2 read gone).resolve_right unpaid
  have unusual : j.dieLeft x u ≠ 1 ∨ braced (Seventeen.neighborsAt j.A x u) := by
    by_cases due : j.dieLeft x u = 1
    · exact .inr (Classical.byContradiction fun no => unpaid ⟨due,no⟩)
    exact .inl due
  exact clear ⟨x,u,t,date,read,read.before,read.short,here,gone,ending,doomed,unusual⟩

theorem within (j : MachineStage g) (bound : k ≤ 2*j.s.Q) :
    slot j.s w k+20000000000000*j.s.high ≤ w+100000000000000*halfRead j.s := by
  have scale : (k:Time)*j.s.high ≤ (2*(j.s.Q:Time))*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast bound) zero_le
  rw [mul_assoc 2] at scale
  change _ ≤ 2*halfRead j.s at scale
  have size := Span.wide j
  have pos := Damage.positive j.s
  unfold slot
  rify at scale size pos ⊢
  linarith only [scale,size,pos]

theorem spacing (j : MachineStage g) (lt : k < n) :
    slot j.s w k + 30000000000000*j.s.high ≤ slot j.s w n := by
  have le : (k:Time)+1 ≤ (n:Time) := by exact_mod_cast (show k+1 ≤ n by omega)
  unfold slot
  rw [add_assoc _ ((k:Time)*_), ← add_one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right le zero_le) _

structure Record (j : MachineStage g) (o : ℤ) (w : Time) (k i : ℕ) (u v : Time) : Prop where
  bound : k ≤ 2*j.s.Q
  date : u ∈ Set.Icc (slot j.s w k) (slot j.s w k+20000000000000*j.s.high)
  event : Debit.Loss j o i u v

theorem Record.early (one : Record j o w k i u v) :
    w+20000000000*j.s.high ≤ v :=
  le_self_add.trans (one.date.1.trans one.event.read.before.le)


theorem Record.interval (one : Record j o w k i u v) :
    u ∈ Set.Icc w (w+2*Thrust.length j.s) := by
  have last := one.date.2.trans (within j one.bound)
  have pos := Thrust.positive j
  refine ⟨le_self_add.trans (le_self_add.trans one.date.1),?_⟩
  unfold Thrust.length
  rify at last pos ⊢;linarith only [last,pos]

theorem Record.long (one : Record j o w k i u v) (prior : w ≤ l) :
    u ≤ l+(Long.cost j.s:Time)*j.s.high := by
  have last := one.date.2.trans (within j one.bound)
  have pos := Thrust.positive j
  rw [Span.long_eq]
  rify at last prior pos ⊢;linarith only [last,prior,pos]

theorem lastSlot (j : MachineStage g) (room : w+10000000000000000*halfRead j.s ≤ E)
    (bound : k ≤ 2*j.s.Q) :
    slot j.s w k+20000000000000*j.s.high+100000000000000*j.s.high ≤ E := by
  have last := within (w:=w) j bound
  have size := Span.wide j
  have pos := Damage.positive j.s
  rify at last room size pos ⊢;linarith only [last,room,size,pos]

theorem Record.separated (one : Record j o w k i u v) (two : Record j o w n i a b)
    (lt : k < n) : v ≤ a := by
  have short : v < u+j.s.high := one.event.read.short
  have last : u ≤ slot j.s w k+20000000000000*j.s.high := one.date.2
  apply le_trans _ ((spacing j lt).trans two.date.1)
  have pos := Damage.positive j.s
  rify at short pos last ⊢
  linarith only [short,pos,last]



end
end Gacs.Paper.Frontier.Cradle.Glass.Blackout
