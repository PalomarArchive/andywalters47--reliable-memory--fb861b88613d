module

public import Post21.Stock

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Post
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


variable {e : j.New} {d : Time} {scar : Fin 2 → ℕ}

namespace Seed
variable (seed : Seed j o b t a w dye) (source : LastOwner (g:=g) j o x b t)
    (row : cohort j.r j.h o t)
include seed source row

theorem aisle (mid : Stage.inside j.s i Curtain.radius) :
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
      (fun h => seed.noRelapse source terminal X u h done base old)
    apply le_trans past.le
    unfold reachSpan
    rw [quote,add_assoc,←add_mul,←add_mul]
    apply add_le_add (le_self_add) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le)
  have wide : a+2*j.s.high+4*j.s.high ≤ w := by
    rw [add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ready.le
  refine ⟨start,stopW,fun x _ => span x,?_,⟨dye,wide,dyedAt mid mark⟩⟩
  rintro x ⟨e,small,rfl⟩
  have buffer : 703 ≤ Curtain.radius := by decide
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
  obtain ⟨c,seen⟩ := seed.column (v:=a+2*j.s.high) side le_self_add
  have site : l < j.s.Q := by unfold Stage.inside at side;omega
  exact ⟨c,seen,fun q h => (mark q h l site).1.live,
    (mark w ⟨le_self_add.trans start.le,le_rfl⟩ l site).2.1⟩


theorem edition (f : Scalar.Symbols j.s) (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree)
    (mid : Stage.inside j.s (Caller.offset j.s f k) Curtain.radius) :
    Edition (g:=g) j o (Caller.offset j.s f k) (a+2*j.s.high) w t := by
  have date := seed.date
  have quote := seed.quote
  have voted := seed.voted
  obtain ⟨left,right⟩ := reachOffset j.s (Ribbon.receiver305 g).scale (Ribbon.receiver305 g).width
    f k mid
  have aisle := seed.aisle source row mid
  refine ⟨left,right,row,aisle,?_,?_,fun l site => (voted l site).2⟩
  · have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    have w₀ := NNReal.coe_nonneg ((j.s.Q:Time)*j.s.high)
    rw [mul_assoc] at date quote
    rw [mul_assoc 500]
    rify at date quote high w₀ ⊢;linarith only [date,quote,high,w₀]
  intro z _ q l h
  have terminal := Sprout.stamped row (show 0 < j.s.Q by have := (stages j.s).1;omega)
  apply seed.noRelapse source terminal z q _ h
  apply le_trans _ l
  rw [quote,add_assoc,←add_mul,←add_mul]
  exact add_le_add le_self_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le)


theorem keepLetters {inkBit : Bool} (soon : t < w+(j.s.compute:Time)*j.s.low)
    (edges : ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
      ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
      Stage.inside j.s (Caller.offset j.s f k) Curtain.radius)
    (ink : Duet.Letters (g:=g) j o w inkBit scar) :
    Duet.Letters (g:=g) j o t inkBit scar := by
  let A := Ribbon.receiver305 g
  intro f away k i
  have ed := seed.edition source row f k (edges f away k)
  have site : i < j.s.Q := Scalar.inside A.scale f k
  have old := ((seed.voted i site).1.1 w seed.past le_rfl).1
  have held := Impact.localHold ed ⟨old.live,old.former⟩ (fun _ ht _ q start read _ =>
    seed.young start (read.before.le.trans ht.2)
      ((read.before.le.trans ht.2).trans_lt soon) site) (Scalar.rail j.s f)
  exact held.trans (ink f away k)

end Seed

end
end Gacs.Paper.Frontier.Cradle.Glass.Post
