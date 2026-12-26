module

public import Twin22.Retain
public import Twin22.Book

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Twin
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

open Shoulder (digit)
variable {e : j.New} {d : Bool}

/-- On either route the actual earlier row and the alleged change
    refer to the same vote and the same physical offset. -/
theorem protectedPair
    (route : Shoulder.Route j e c X z x b)
    (near : b ≤ z+2000000*j.s.high) (short : e.v ≤ b+1300*halfRead j.s) :
    ¬Phase.Unequal j e c z b := by
  rintro ⟨a,w,f,k,q,v,date,jump,inside,safe,ed,_,bq,stop,_,read,_,_,_,_,_,unequal⟩
  obtain ⟨p₀,p,a',w',dye,stamp,when₀,_,_,_,row⟩ := route.earlier near short
  have eqA : a' = a := add_right_cancel (stamp.trans date.symm)
  subst a'
  have eqW : w' = w := when₀.trans jump.symm
  rw [eqW] at row
  let i := Caller.offset j.s f k
  let y := pitch j e.x i
  let d := Scalar.rail j.s f
  have site : i < j.s.Q := Scalar.inside (Ribbon.receiver305 g).scale f k
  obtain ⟨u,studio,_⟩ := row.execute
  have initial := installed studio site d
  have stock := ((row.voted i site).1.1 w row.past le_rfl).1
  have wq : w ≤ q := by
    rify at date jump bq ⊢
    linarith only [date,jump,bq,NNReal.coe_nonneg (halfRead j.s)]
  have endAt := read.before.le.trans stop.2
  apply unequal
  refine retainPair ed ⟨stock.live,stock.former⟩ wq endAt d initial ?_
  intro t where₀ member
  have lo : b ≤ t := by
    by_contra! early
    refine route.owner.1.2 y t early ?_ member
    rw [mul_assoc]
    change b ≤ t+600*halfRead j.s
    have first := where₀.1
    rify at date jump first ⊢
    linarith only [date,jump,first,NNReal.coe_nonneg (halfRead j.s)]
  exact Phase.shallow route ed date near short site inside safe lo (where₀.2.trans endAt) member

/-- The common book interval is derived at this caller. No condition
    on the existence or date of a previous stamp is passed in. -/
theorem impression
    (init : j.startBirth) (noRecent : ¬RecentStrike j e)
    (noBook : ¬BlankBook j e) (noVac : ¬DryVacant j e) (owner : Twin j e) :
    sealedRead (g:=g) j e := by
  obtain ⟨x,b,last,short⟩ := owner
  have budget : 1300*halfRead j.s ≤ Blank.cycleCost j :=
    (mul_le_mul_of_nonneg_right (by norm_num : (1300:Time) ≤ 4000000000) zero_le).trans
      (Blank.reserveCost j)
  obtain ⟨_,past,X,z,cluster,_,near⟩ :=
    window e noRecent noBook noVac last (short.trans (add_le_add_right budget _))
  have late : bookStart j e.v < b := by
    have pos := Damage.positive j.s
    have size := Blank.room j
    rify at past pos size budget ⊢
    linarith only [past,pos,size,budget]
  have route : Shoulder.Route j e (bookStart j e.v) X z x b :=
    ⟨init,.inr ⟨rfl,(add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (132:Time) ≤ 263) zero_le) _).trans past⟩,cluster,last,late⟩
  exact route.short near.le short (fun early => protectedPair route near.le short
    (Phase.transfer route near.le short early))

end
end Gacs.Paper.Frontier.Cradle.Glass.Twin
