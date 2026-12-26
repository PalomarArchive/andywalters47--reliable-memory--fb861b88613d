module

public import Passage22.Stamp

/-! CLAUDE_1, 22 December 2026. §17.5 → §19.5. One full row after a strike
excludes old strays at every site of the colony 57031 dwells later. The
passage tools then start right after a strike, not hundreds of sweeps later. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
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
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E T : Time}
    {i k n m : ℕ}

/-- A member at the same site within the last `reachSpan` is enough. -/
theorem no_stray (dry : j.clearBand o d E) (early : d+12*j.s.high ≤ z)
    (row : cohort j.r j.h o z) (after : z+57031*j.s.high ≤ v)
    (near : v ≤ z+1000000*halfRead j.s) (done : v ≤ E)
    (base : Twelve.colony y (atCell j.A ⟨y,v⟩).toHead = o) :
    ¬Mature (atCell j.A ⟨y,v⟩) (15000000*j.s.Q) := by
  intro old
  obtain ⟨n,site,rfl⟩ := Cradle.Splice.writer base
  have pos := Damage.positive j.s
  have wide := Span.wide j
  obtain ⟨a,aa⟩ := exists_add_of_le (show 2*j.s.high ≤ z by
    rify at early pos ⊢; linarith only [early,pos,NNReal.coe_nonneg d])
  have da : d+10*j.s.high ≤ a := by
    rify at early aa ⊢; linarith only [early,aa]
  have span : v ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc]
    change v ≤ a+10000000*halfRead j.s
    rify at aa near wide pos ⊢; linarith only [aa,near,wide,pos]
  have floor : 2*j.s.high ≤ a := by
    rify at da pos ⊢; linarith only [da,pos,NNReal.coe_nonneg d]
  have scan : PaidRow (g:=g) j o a v := (Damage.checked_from dry).paid da done floor span
  refine Impact.oldExcludes j scan base old (u:=z) (y:=pitch j o n) ?_
    (Sprout.stamped row site) (.inr ⟨after,?_⟩)
  · rify at aa pos ⊢; linarith only [aa,pos]
  simp

/-- After the first full row in the clean interval the colony stays swept. -/
theorem swept_from (dry : j.clearBand o d E) (early : d+12*j.s.high ≤ z)
    (row : cohort j.r j.h o z) (link : linkedDates j.r j.h o c T) (cz : c ≤ z) (stop : E ≤ T) :
    Spent (g:=g) j o (z+57031*j.s.high) E := by
  intro v date y base
  have wide := Span.wide j
  have pos := Damage.positive j.s
  rcases le_total v (z+1000000*halfRead j.s) with near|far
  · exact no_stray dry early row date.1 near date.2 base
  obtain ⟨b,bb⟩ := exists_add_of_le (le_add_self.trans date.1 : 57031*j.s.high ≤ v)
  have cb : c ≤ b := by
    rify at bb far wide pos cz ⊢; linarith only [bb,far,wide,pos,cz]
  have bT : b ≤ T := by
    have := date.2.trans stop
    rify at bb this pos ⊢; linarith only [bb,this,pos]
  obtain ⟨p,_,pb,bp,cand⟩ := link b ⟨cb,bT⟩
  rw [two_halves] at bp
  refine no_stray dry (early.trans ?_) cand.2.2 ?_ ?_ date.2 base
  · rify at bb far wide pos bp ⊢; linarith only [bb,far,wide,pos,bp]
  · rify at bb pb ⊢; linarith only [bb,pb]
  rify at bb bp wide pos ⊢; linarith only [bb,bp,wide,pos]

/-- A passage strip that begins right after the first full row. -/
theorem Strip.start (init : j.startBirth) (dry : j.clearBand o d E)
    (early : d+12*j.s.high ≤ z) (row : cohort j.r j.h o z)
    (link : linkedDates j.r j.h o c T) (cz : c ≤ z) (stop : E ≤ T)
    (last : cohort j.r j.h o E) : Strip j o d (z+57031*j.s.high) E := by
  have pos := Damage.positive j.s
  refine ⟨init,dry,?_,swept_from dry early row link cz stop,last⟩
  rify at early pos ⊢; linarith only [early,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Strip.start
