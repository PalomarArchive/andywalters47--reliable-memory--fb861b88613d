module

public import Blackout22.Cohort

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

/-- Specialize the prefix only at the final call. -/
theorem earlyOwner (route : Blank.Route j e c X z x b) (first : b < c+200010*j.s.high)
    (late : c+j.s.next.high+10000000000000000000000000000*halfRead j.s < z) : False := by
  have pos := Damage.positive j.s
  have wide := Span.wide j
  have far := Thrust.positive j
  have hit : Damage.Hit j e.x c e.v X z := by
    rcases route.cluster.anchor with eq|hit
    · exact ((le_self_add.trans le_self_add).not_gt (late.trans_eq eq)).elim
    exact hit
  have endAt := hit.2.2.1
  have cz : c+2000*halfRead j.s+10000000000000000*halfRead j.s+200*j.s.high ≤ z := by
    rify at late wide pos ⊢
    linarith only [late,wide,pos,NNReal.coe_nonneg j.s.next.high]
  obtain ⟨E,eq⟩ := exists_add_of_le (le_add_self.trans cz)
  rw [add_comm] at eq
  have done : E ≤ e.v := by
    rify at endAt eq pos ⊢
    linarith only [endAt,eq,pos]
  let q := c+2000*halfRead j.s
  have room : q+10000000000000000*halfRead j.s ≤ E :=
    le_of_add_le_add_right (cz.trans eq.le)
  obtain ⟨s,date⟩ := exists_add_of_le (le_add_self.trans room)
  rw [add_comm] at date
  have start := le_of_add_le_add_right (room.trans date.le)
  have pre : Prefix j e.x c X z x b e.v q E := by
    refine ⟨e.cap.1.2.2,route.owner,route.cluster,route.earlyFloor.le,done,?_,?_,?_⟩
    · exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans eq.ge
    · have m : max b (c+10*j.s.high) ≤ c+200010*j.s.high :=
        max_le first.le (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
      unfold q
      generalize max b (c+10*j.s.high) = B at m ⊢
      rify at m pos wide ⊢; linarith only [m,pos,wide]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans room
  have available : q+j.s.next.high ≤ s+1000000000000000000000000000000*halfRead j.s := by
    unfold q
    rify at eq date late pos far wide ⊢;linarith only [eq,date,late,pos,far,wide]
  obtain ⟨p,qp,pe,stamp⟩ := pre.capture route.init start date.ge available
  have cp : c ≤ p := le_self_add.trans qp.le
  exact route.missing ⟨p,stamp,pe.trans_le done,route.recent.trans (add_le_add_left cp _)⟩

theorem book (route : Blank.Route j e c X z x b) (near : b ≤ z+2000000*j.s.high)
    (onset : ¬Onset j e) (reach : ¬Reach j e) (cross : ¬Cross j e)
    (no : ¬Passage j e) : False := by
  have pos := Damage.positive j.s
  have wide := Span.wide j
  have now := timing route.init no route.recent route.owner near route.cluster
  have hist : e.v = c+2*j.s.next.high := by
    rcases route.history with ⟨start,eq⟩|late
    · have first : j.s.next.high < e.v := le_add_self.trans_lt e.late
      rify at start eq first now pos wide
      linarith only [start,eq,first,now,pos,wide]
    exact late
  have late : c+j.s.next.high+10000000000000000000000000000*halfRead j.s < z := by
    rify at now hist ⊢;linarith only [now,hist]
  rcases lt_or_ge b (c+200010*j.s.high) with early|after
  · exact earlyOwner route early late
  have absent (p : Time) (_ : b ≤ p) (stamp : RecentStamp j e.x p e.v) : False :=
    route.missing ⟨p,stamp⟩
  have close : z < b+5000*halfRead j.s :=
    lt_of_not_ge fun far => reach ⟨x,b,c,X,z,route.owner,route.cluster,route.earlyFloor,after,
      route.recent,far,absent⟩
  have price := Blank.duration j
  have fee := Blank.reserveCost j
  have past : c+132*Blank.cycleCost j ≤ b := by
    rify at late close price wide pos ⊢;linarith only [late,close,price,wide,pos]
  have deadline : e.v ≤ b+j.s.next.high+129*Blank.cycleCost j := by
    rify at hist late close fee wide pos ⊢;linarith only [hist,late,close,fee,wide,pos]
  have cb : c < b := (lt_add_of_pos_right c (show 0 < 200010*j.s.high by positivity)).trans_le after
  rcases le_or_gt (16*z) (16*b+halfRead j.s) with low|high
  · exact onset ⟨x,b,c,X,z,route.owner,.inr ⟨route.date.symm,past⟩,cb,route.cluster,near,low,deadline,absent⟩
  exact cross ⟨x,b,c,X,z,route.owner,.inr ⟨route.date.symm,past⟩,cb,route.cluster,high,close,deadline,absent⟩

theorem recent (init : j.startBirth) (blank : ¬BlankBook j e)
    (onset : ¬Onset j e) (reach : ¬Reach j e) (cross : ¬Cross j e)
    (no : ¬Passage j e) : ∃ c, RecentStamp j e.x c e.v := by
  by_contra missing
  have row := e.cap.1.2.2
  obtain ⟨x,b,owner⟩ := FirstInk.latest (Sprout.stamped row (show 0 < j.s.Q by
    have := stockWidth j;omega))
  obtain ⟨X,z,cluster⟩ := Blank.book_cluster e
  have near : b ≤ z+2000000*j.s.high :=
    le_of_not_ge fun early => blank ⟨missing,x,b,X,z,owner,cluster,.inl early⟩
  exact book ⟨init,missing,rfl,cluster,owner⟩ near onset reach cross no

end
end Gacs.Paper.Frontier.Cradle.Glass.Blackout
