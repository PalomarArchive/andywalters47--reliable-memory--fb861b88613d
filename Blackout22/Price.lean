module

public import Blackout22.Pin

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

open Stage.RecoveryWindow Spread Impact

/-- A surviving owner and a final cohort rule out any advanced
stock on a recently clear band beyond the last owner. -/
theorem noLate (row : cohort j.r j.h o t) (owner : LastOwner (g:=g) j o x b t)
    (dry : j.clearBand o d E) (cap : m ≤ 30000000*j.s.Q)
    (early : b+1202*halfRead j.s ≤ v) (start : d+10*j.s.high+1202*halfRead j.s ≤ v)
    (inside : v ≤ E) (done : v ≤ t)
    (base : Twelve.colony y (atCell j.A ⟨y,v⟩).toHead = o)
    (old : Mature (atCell j.A ⟨y,v⟩) m) : False := by
  have last := owner
  have terminal := Sprout.stamped row (show 0 < j.s.Q from by have := stockWidth j;omega)
  let M := (j.s.Q:Time)*j.s.high
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have qsize := (stages j.s).1
  have wide : 3*j.s.high ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
  change b+1202*M ≤ v at early
  obtain ⟨a,aa⟩ := exists_add_of_le (show 1190*M ≤ v by
    rify at early high wide ⊢;linarith only [early,high,wide,NNReal.coe_nonneg b])
  let w := a+2*j.s.high
  let u := w+600*M
  have floor : 2*j.s.high ≤ a := by
    rify at early high wide aa ⊢;linarith only [early,high,wide,aa,NNReal.coe_nonneg b]
  have span : v ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc]
    change v ≤ a+10000000*M
    rify at aa high wide ⊢;linarith only [aa,high,wide]
  have bw : b < w := by
    unfold w
    rify at aa early wide high ⊢;linarith only [aa,early,wide,high]
  have sw : a+j.s.high < w := by
    unfold w
    rify at high ⊢;linarith only [high]
  have pay : u+oldLag j.s j.s.Q ≤ v := by
    have eq : oldLag j.s j.s.Q = 533*M := by unfold oldLag M;ring
    rw [eq]
    unfold u w
    rify at wide high aa ⊢;linarith only [wide,high,aa]
  have endAt : w ≤ t := le_self_add.trans ((le_self_add.trans pay).trans done)

  have scan : PaidRow (g:=g) j o a v := by
    have da : d+10*j.s.high ≤ a := by
      change d+10*j.s.high+1202*M ≤ v at start
      rify at start aa high wide ⊢
      linarith only [start,aa,high,wide]
    exact (Damage.checked_from dry).paid da inside floor span
  have cost : Mature (atCell j.A ⟨y,v⟩) (30000000*j.s.Q) :=
    ⟨old.live,old.former,old.age.trans (Nat.add_le_add_left cap _)⟩
  have gap (X : ℤ) (q : Time) (lo : w ≤ q) (hi : q ≤ w+600*(j.s.Q:Time)*j.s.high)
      (active : belonging j.A o X q) : False := by
    rw [mul_assoc] at hi
    exact Reach.excludes j scan base cost (sw.trans_le lo) active
      ((add_le_add_left hi _).trans pay)
  obtain ⟨Y,n,st,finish,act⟩ := firstFrom terminal endAt (.inr gap)
  exact (bw.trans_le st).not_ge (last.2.2 Y n finish act)


/-- The budget is uniform in the position of the owner and in
the relative order of the owner and the dry start. -/
theorem spent (row : cohort j.r j.h o t) (owner : LastOwner (g:=g) j o x b t)
    (dry : j.clearBand o d E) (endAt : E ≤ t) :
    Spent (g:=g) j o (max b (d+10*j.s.high)+1202*halfRead j.s) E := by
  intro v range y base old
  exact noLate row owner dry (m:=15000000*j.s.Q) (by omega)
    ((add_le_add_left (le_max_left _ _) _).trans range.1)
    ((add_le_add_left (le_max_right _ _) _).trans range.1)
    range.2 (range.2.trans endAt) base old

theorem post (row : cohort j.r j.h o t) (owner : LastOwner (g:=g) j o x b t)
    (cluster : Damage.Cluster j o c t X z) (near : b ≤ z+2000000*j.s.high) :
    Spent (g:=g) j o (z+2000*halfRead j.s) t := by
  have size := Span.wide j
  have high := Damage.positive j.s
  have start : max b (z+40*j.s.high+10*j.s.high)+1202*halfRead j.s ≤ z+2000*halfRead j.s := by
    rcases le_total b (z+40*j.s.high+10*j.s.high) with f|f
    · rw [max_eq_right f]; rify at size high ⊢; linarith only [size,high]
    rw [max_eq_left f]; rify at size high near ⊢; linarith only [size,high,near]
  intro v range
  exact spent row owner cluster.dry le_rfl v ⟨start.trans range.1,range.2⟩

/-- Timing applies also when earlier stamps are known. -/
theorem timing (_init : j.startBirth) (no : ¬Passage j e)
    (recent : e.v ≤ c+2*j.s.next.high)
    (owner : LastOwner (g:=g) j e.x x b e.v) (near : b ≤ z+2000000*j.s.high)
    (cluster : Damage.Cluster j e.x c e.v X z) :
    e.v+10000000000000000000000000000*halfRead j.s < z+j.s.next.high := by
  have row := e.cap.1.2.2
  have cz : c ≤ z+8*j.s.high := by
    rcases cluster.anchor with eq|hit
    · rw [eq];exact le_self_add
    exact hit.2.1.le
  have size := Span.wide j
  have pos := Damage.positive j.s
  by_contra! short
  apply no
  refine ⟨z+40*j.s.high,z+2000*halfRead j.s,cluster.dry,?_,post row owner cluster near,?_,?_⟩
  · rify at size pos ⊢; linarith only [size,pos]
  · rify at size pos recent cz ⊢; linarith only [size,pos,recent,cz]
  rify at size pos short ⊢; linarith only [size,pos,short]

theorem hitTiming (init : j.startBirth) (no : ¬Passage j e)
    (recent : e.v ≤ c+2*j.s.next.high)
    (owner : LastOwner (g:=g) j e.x x b e.v) (near : b ≤ z+2000000*j.s.high)
    (hit : Damage.Hit j e.x c e.v X z) :
    e.v+10000000000000000000000000000*halfRead j.s < z+j.s.next.high :=
  timing init no recent owner near (Blank.cluster_of (e:=e) recent hit)

end
end Gacs.Paper.Frontier.Cradle.Glass.Blackout
