module

public import Recent22.Settlement
public import Recent22.Shield

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recent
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


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}

structure BallotAt (j : MachineStage g) (o : ℤ) (b c t a w : Time) (dye : Bool)
    (scar : Fin 2 → ℕ) : Prop where
  start : c ≤ a
  ready : a+267*j.s.high < w
  low : w ≤ a+500*halfRead j.s
  quote : b ≤ a+1300*halfRead j.s
  stop : w ≤ t
  voted : Splice.Voted j o a w dye
  seen : ∀ i < j.s.Q, Splice.Watched j (Splice.pitch j o i) o a w
  ink : Duet.Letters (g:=g) j o w (inkAt j o w) scar
  early : ∀ i < j.s.Q, ∀ q ∈ Set.Ico w b, belonging j.A o (pitch j o i) q →
    posAge j (pitch j o i) q < j.s.compute

namespace BallotAt
variable (seed : BallotAt j o b c t a w dye scar) (clock : Clock j o b t s)
    (source : LastOwner (g:=g) j o x b t) (row : cohort j.r j.h o t)
    (shield : Shield j o c t scar)
include seed clock source row shield

omit shield in
theorem aisle (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip o i 1000000000000000 c t) :
    Aisle (g:=g) j o (pitch j o i) (a+2*j.s.high) w t := by
  have ready := seed.ready
  have voted := seed.voted
  have quote := seed.quote
  have stopW := seed.stop
  have start₀ : a+3*j.s.high < w := (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 267) zero_le) _).trans_lt ready
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have early : a+j.s.high < a+2*j.s.high := by
    rw [two_mul,←add_assoc]
    exact lt_add_of_pos_right _ pos
  have start : a+2*j.s.high+j.s.high < w := by
    rw [add_assoc,←add_one_mul,show (2:Time)+1=3 by norm_num]
    exact start₀
  have mark (q : Time) (range : q ∈ Set.Icc (a+2*j.s.high) w) :
      Cradle.Splice.Mark j o q dye (lossJ j.s) := by
    intro k site
    have high := (voted k site).1
    have old := high.1 q (early.trans_le range.1) range.2
    exact ⟨old.1,old.2.1,high.2 q (early.trans_le range.1) range.2⟩

  have terminal := Sprout.stamped row (show 0 < j.s.Q by have := (stages j.s).1;omega)
  have span (X : ℤ) (u : Time) (done : u ≤ t)
      (base : Twelve.colony X (atCell j.A ⟨X,u⟩).toHead = o)
      (old : Mature (atCell j.A ⟨X,u⟩) (15000000*j.s.Q)) :
      u ≤ a+2*j.s.high+reachSpan j.s := by
    have past := lt_of_not_ge
      (fun h => clock.noRelapse source terminal X u h done base old)
    apply le_trans past.le
    unfold reachSpan
    rw [mul_assoc 1200,mul_assoc 10000000]
    change b+1200*halfRead j.s ≤ a+2*j.s.high+10000000*halfRead j.s
    have size := Glass.Barrier.huge j
    have pos := Damage.positive j.s
    rify at quote size pos ⊢;linarith only [quote,size,pos]
  have wide : a+2*j.s.high+4*j.s.high ≤ w := by
    rw [add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ready.le
  have core : Stage.inside j.s i Curtain.radius := by
    have small : Curtain.radius ≤ 1000000000000000 := by decide
    unfold Stage.inside at mid ⊢
    omega
  refine ⟨start,stopW,fun x _ => span x,?_,⟨dye,wide,dyedAt core mark⟩⟩
  rintro x ⟨e,small,rfl⟩
  have mid₀ := mid
  unfold Stage.inside at mid
  rw [abs_le] at small
  let l := ((i:ℤ)+e).toNat
  have cast : (l:ℤ) = (i:ℤ)+e := by unfold l;omega
  have eq : pitch j o i + e*j.s.B = pitch j o l := by
    unfold Splice.pitch Nineteen.place
    rw [cast]
    ring
  change Seventeen.Locus.Column j.A (pitch j o i + e*j.s.B) (a+2*j.s.high) t ∧ _
  rw [eq]
  have side : Stage.inside j.s l 1 := by unfold Stage.inside;omega
  obtain ⟨col,seen⟩ := shifted (l:=l) mid₀ safe (by rw [abs_le];omega) seed.start
  have site : l < j.s.Q := by unfold Stage.inside at side;omega
  exact ⟨col,seen,fun q h => (mark q h l site).1.live,
    (mark w ⟨le_self_add.trans start.le,le_rfl⟩ l site).2.1⟩


theorem edition (f : Scalar.Symbols j.s) (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree)
    (away : Twenty.outside scar f.val) :
    Edition (g:=g) j o (Caller.offset j.s f k) (a+2*j.s.high) w t := by
  have mid := (shield.small.2 f away k).1
  have quote := seed.quote
  have voted := seed.voted
  obtain ⟨left,right⟩ := reachOffset j.s (Ribbon.receiver305 g).scale (Ribbon.receiver305 g).width
    f k mid
  have aisle := seed.aisle clock source row (shield.2 f away k).1 (shield.2 f away k).2
  refine ⟨left,right,row,aisle,?_,?_,fun l site => (voted l site).2⟩
  · rw [mul_assoc 500]
    exact seed.low.trans (add_le_add_left le_self_add _)
  intro z _ q l h
  have terminal := Sprout.stamped row (show 0 < j.s.Q by have := (stages j.s).1;omega)
  apply clock.noRelapse source terminal z q _ h
  apply le_trans _ l
  rw [mul_assoc 1200,mul_assoc 3000]
  change b+1200*halfRead j.s ≤ a+2*j.s.high+3000*halfRead j.s
  have size := Glass.Barrier.huge j
  have pos := Damage.positive j.s
  rify at quote size pos ⊢;linarith only [quote,size,pos]

theorem letters (soon : t < s+(j.s.compute:Time)*j.s.low) :
    Duet.Letters (g:=g) j o t (inkAt j o w) scar := by
  let A := Ribbon.receiver305 g
  intro f away k i
  have ed := seed.edition clock source row shield f k away
  have site : i < j.s.Q := Scalar.inside A.scale f k
  have past : a+j.s.high < w := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt seed.ready
  have old := ((seed.voted i site).1.1 w past le_rfl).1
  have young (q : Time) (start : w ≤ q) (last : q ≤ t)
      (mem : belonging j.A o (pitch j o i) q) : posAge j (pitch j o i) q < j.s.compute := by
    rcases lt_or_ge q b with prior|later
    · exact seed.early i site q ⟨start,prior⟩ mem
    exact clock.young (le_self_add.trans (clock.date.le.trans later)) last
      (last.trans_lt soon) site mem
  have held := Impact.localHold ed ⟨old.live,old.former⟩ (fun _ ht _ q start read _ =>
    young q start (read.before.le.trans ht.2)) (Scalar.rail j.s f)
  exact held.trans (seed.ink f away k)
end BallotAt

theorem Route.keep (route : Route j e c X z x b) (shield : Shield j e.x c e.v scar)
    (vote : BallotAt j e.x b c e.v a w dye scar) : Sealed (g:=g) j e scar := by
  obtain ⟨s,date⟩ := route.resetDate
  have clock := route.clock date
  have letters := vote.letters clock route.owner (Route.now e) shield (route.short clock)
  exact from_vote route.owner vote.ready vote.quote vote.stop vote.seen letters

end
end Gacs.Paper.Frontier.Cradle.Glass.Recent
