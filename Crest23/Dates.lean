module

public import Cross22.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Onset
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

open Shoulder (Pick)
open Spine.Passage.Chain

theorem coldShort (route : Spring.Route j e c X z x b)
    (chosen : Pick j e.x b z e.v q n)
    (near : b ≤ z+2000000*j.s.high) (close : 16*z ≤ 16*b+halfRead j.s)
    (site : i < j.s.Q) (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v)
    (long : b+9000000*halfRead j.s ≤ e.v) :
    ¬fullHeat j e.x ⌈start j q⌉₊ := by
  have low := Nat.le_ceil (start j q)
  have high : (⌈start j q⌉₊:Time) ≤ start j q+1 := (Nat.ceil_lt_add_one zero_le).le
  have time : (⌈start j q⌉₊:Time)+3000*j.s.high ≤ e.v := by
    have stock := chosen.before
    have one := Shoulder.unit j
    have pos := Damage.positive j.s
    have big := Span.wide j
    unfold start at high ⊢
    rify at stock long one pos big high ⊢
    linarith only [stock,long,one,pos,big,high]
  rcases le_or_gt q (max b z+3000000000*j.s.high) with first|late
  · exact early route chosen near close site mid safe low high time first
  obtain ⟨k,inside,h⟩ := Frost.late route chosen late low high (le_self_add.trans time)
  intro hot
  exact (h (hot k inside).1).not_ge (hot k inside).2

end
end Gacs.Paper.Frontier.Cradle.Glass.Onset

namespace Gacs.Paper.Frontier.Cradle.Glass.Cross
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

open Spine Spine.Passage Spine.Passage.Chain

variable {E : Time} {D : Bool} {m : ℕ}


open Shoulder (Pick)
open Cradle.Glass.Reach (Before StockEnd)

open Onset (start fullHeat)

theorem hotShort (route : Spring.Route j e c X z x b)
    (chosen : Pick j e.x z z e.v q n)
    (short : z < b+5000*halfRead j.s)
    (span : b+9000000*halfRead j.s ≤ e.v)
    (warm : fullHeat j e.x ⌈start j q⌉₊) :
    z ≤ (⌈start j q⌉₊:Time) ∧ (⌈start j q⌉₊:Time) ≤ z+23000000002*j.s.high ∧
      (⌈start j q⌉₊:Time) ≤ e.v := by
  have low := Nat.le_ceil (start j q)
  have high : (⌈start j q⌉₊:Time) ≤ start j q+1 := (Nat.ceil_lt_add_one zero_le).le
  have unit := Shoulder.unit j
  have size := Span.wide j
  have stop : (⌈start j q⌉₊:Time) ≤ e.v := by
    have cap := chosen.before
    unfold Onset.start at high ⊢
    rify at unit size high cap short span ⊢
    linarith only [unit,size,high,cap,short,span]
  have limit : q ≤ max z z+3000000000*j.s.high := by
    by_contra! bad
    obtain ⟨i,inside,miss⟩ := late route chosen bad low high stop
    obtain ⟨mem,heat⟩ := warm i inside
    exact heat.not_gt (miss mem)
  have lo := chosen.after
  rw [max_self] at lo limit
  refine ⟨?_,?_,stop⟩
  · unfold Onset.start at low ⊢
    rify at unit low lo ⊢
    linarith only [unit,low,lo]
  unfold Onset.start at high ⊢
  rify at unit high limit ⊢
  linarith only [unit,high,limit]

end
end Gacs.Paper.Frontier.Cradle.Glass.Cross
