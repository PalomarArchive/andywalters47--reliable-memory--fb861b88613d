module

public import Cross22.Deadline

@[expose] public section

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

/-- Each sector pitch receives its own sighting before E. The transfer
uses the real predecessor at every intervening pitch. -/
theorem Opening.sightings (f : Opening j e c X z x b E t)
    (pick : StockEnd j e.x b E q n) (early : q+80000000000000*j.s.high < E) :
    Sightings j e.x (q+1+3014000000000*j.s.high) E := by
  have floor : 4*j.s.high ≤ E := f.pre.floor.trans
    (pick.bq.trans (le_self_add.trans early.le))
  obtain ⟨u,eq⟩ := exists_add_of_le floor
  rw [add_comm] at eq
  have date := f.date
  have start := f.start
  have stop := f.stop
  have unit := Shoulder.unit j
  have base : b ≤ u := by
    have bq := pick.bq
    rify at early eq bq unit ⊢
    linarith only [early,eq,bq,unit]
  have order : u ≤ t := le_self_add.trans (eq.ge.trans (le_self_add.trans (date.le.trans start)))
  have short : t ≤ u+30000000000*j.s.high := by
    rify at eq unit date stop ⊢
    linarith only [eq,unit,date,stop]
  intro i _ D side
  obtain ⟨h,way,hi,ih,s,range,mem⟩ := nearObservation f.pre base f.done order short f.hot side
  refine f.pre.walk pick way side hi ih le_self_add ?_ (range.2.trans eq.ge) mem
  refine le_trans ?_ range.1
  rw [Nat.cast_ofNat]
  rify at unit early eq ⊢
  linarith only [unit,early,eq]

theorem Opening.stamp (f : Opening j e c X z x b E t) :
    ∃ p, b ≤ p ∧ RecentStamp j e.x p e.v := by
  have unit := Shoulder.unit j
  have time : b+250000*j.s.high ≤ E :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans f.margin.le
  obtain ⟨q,n,pick,on⟩ := prefixPick j e time
  have early := f.deadline pick on
  refine f.pre.stamp pick ?_ (f.sightings pick early)
  rify at unit early ⊢
  linarith only [unit,early]

/-- Any fully heated bulk observation in this time interval forces a
strict stamp after the owner, regardless of the later protected site. -/
theorem from_hot (route : Spring.Route j e c X z x b)
    (cost : 16*b+halfRead j.s < 16*z) (short : z < b+5000*halfRead j.s)
    (start : z ≤ t) (stop : t ≤ z+23000000002*j.s.high)
    (done : t ≤ e.v) (hot : Onset.fullHeat j e.x t) :
    ∃ p, b ≤ p ∧ RecentStamp j e.x p e.v := by
  have size := Span.wide j
  have pos := Damage.positive j.s
  have room : 200*j.s.high ≤ z := by
    rify at size pos cost ⊢
    linarith only [size,pos,cost,NNReal.coe_nonneg b]
  obtain ⟨E,eq⟩ := exists_add_of_le room
  rw [add_comm] at eq
  have before : E ≤ z := le_self_add.trans eq.ge
  have pre : Before j e c X z x b E := by
    refine ⟨route,before.trans (start.trans done),?_,before.trans short.le⟩
    rify at pos eq ⊢
    linarith only [pos,eq]
  have f : Opening j e c X z x b E t := ⟨pre,eq.symm,cost,start,stop,done,hot⟩
  exact f.stamp

end
end Gacs.Paper.Frontier.Cradle.Glass.Cross
