module

public import Centre22.Result
public import Blackout22.Result
public import Reach22.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Reach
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


/-- Reconstruct a settled reading before the strike, using only
individual observations from the final physical cohort. -/
theorem prior3000 (route : Spring.Route j e c X z x b)
    (far : b+5000*halfRead j.s ≤ z) (long : b+3000*halfRead j.s ≤ e.v) :
    ∃ p, b ≤ p ∧ RecentStamp j e.x p e.v := by
  let E := b+3000*halfRead j.s
  have size := Span.wide j
  have pos := Damage.positive j.s
  have f : Before j e c X z x b E := by
    refine ⟨route,?_,?_,?_⟩
    · exact long
    · unfold E
      rify at size pos far ⊢
      linarith only [size,pos,far]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨q,n,pick,endAt⟩ := f.pick
  have enough : b+1202*halfRead j.s ≤ E :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have space : q+1+14000000000000*j.s.high ≤ E := by
    have one := Shoulder.unit j
    unfold E
    rify at one endAt size pos ⊢
    linarith only [one,endAt,size,pos]
  exact f.stamp pick
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans space)
    (f.sightings pick far enough space)


abbrev BookOrLast (j : MachineStage g) (e : j.New) (c : Time) :=
  LastStamp j e.x c e.v ∨ (bookStart j e.v = c ∧ ¬∃ d, RecentStamp j e.x d e.v)

theorem route_of_near (init : j.startBirth)
    (owner : LastOwner (g:=g) j e.x x b e.v)
    (cut : ∀ d, RecentStamp j e.x d e.v → d+600*halfRead j.s < b)
    (cursor : BookOrLast j e c) (cluster : Damage.Cluster j e.x c e.v X z)
    (near : b ≤ z+2000000*j.s.high) : Spring.Route j e c X z x b := by
  have wide := Span.wide j
  have pos := Damage.positive j.s
  rcases cursor with last|⟨date,missing⟩
  · have stride := cut _ last.toRecentStamp
    refine ⟨init,cluster.old_enough init last,?_,last.recent,cluster,owner⟩
    rify at wide pos stride ⊢
    linarith only [wide,pos,stride]
  have route : Blank.Route j e c X z x b := ⟨init,missing,date,cluster,owner⟩
  have noP : ¬Passage j e := by
    rintro ⟨d,w,dry,warm,spent,recent,avail⟩
    obtain ⟨p,wp,pv,stamp⟩ := passage_stamped g j init e d w dry warm spent recent avail
    exact missing ⟨p,stamp,pv,recent.trans (add_le_add_left wp.le _)⟩
  have now := Blackout.timing init noP route.recent owner near cluster
  have hist : e.v = c+2*j.s.next.high := by
    rcases route.history with ⟨start,eq⟩|late
    · have first : j.s.next.high < e.v := le_add_self.trans_lt e.late
      rify at start eq first now pos wide
      linarith only [start,eq,first,now,pos,wide]
    exact late
  have late : c+j.s.next.high+10000000000000000000000000000*halfRead j.s < z := by
    rify at now hist ⊢;linarith only [now,hist]
  exact ⟨init,route.earlyFloor,le_of_not_gt fun h => Blackout.earlyOwner route h late,
    route.recent,cluster,owner⟩

theorem force_after (init : j.startBirth)
    (owner : LastOwner (g:=g) j e.x x b e.v)
    (cut : ∀ d, RecentStamp j e.x d e.v → d+600*halfRead j.s < b)
    (cursor : BookOrLast j e c) (cluster : Damage.Cluster j e.x c e.v X z)
    (far : b+5000*halfRead j.s ≤ z) : False := by
  have wide := Span.wide j
  have pos := Damage.positive j.s
  have pay := route_of_near init owner cut cursor cluster ((le_self_add.trans far).trans le_self_add)
  have done : z ≤ e.v+3*j.s.high := by
    rcases cluster.anchor with eq|hit
    · exact eq.le.trans ((le_self_add.trans (pay.gap.trans owner.2.1)).trans le_self_add)
    exact hit.2.2.1
  have long : b+3000*halfRead j.s ≤ e.v := by
    rify at far done wide pos ⊢
    linarith only [wide,pos,far,done]
  obtain ⟨p,bp,stamp⟩ := prior3000 pay far long
  exact (bp.trans le_self_add).not_gt (cut p stamp)
end
end Gacs.Paper.Frontier.Cradle.Glass.Reach
