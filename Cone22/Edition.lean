module

public import Cone22.Threshold

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Cone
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
namespace BallotAt
variable (seed : BallotAt j o b c t a w dye scar)
include seed

theorem columns (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip o i 1000000000000000 c t)
    (x : ℤ) (near : Near j.s (pitch j o i) x 700) :
    Seventeen.Locus.Column j.A x (a+2*j.s.high) t ∧
      ∀ q ∈ Set.Icc (a+2*j.s.high) t, viewed j.A x q := by
  rcases near with ⟨e,small,rfl⟩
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
  exact Recent.shifted (l:=l) mid₀ safe (by rw [abs_le];omega) (le_self_add.trans seed.start)

theorem aisle (late : ∀ x, Near j.s (pitch j o i) x 700 →
    ∀ v, a+2*j.s.high+3000*(j.s.Q:Time)*j.s.high ≤ v → v ≤ t →
    Twelve.colony x (atCell j.A ⟨x,v⟩).toHead = o →
    ¬Mature (atCell j.A ⟨x,v⟩) (15000000*j.s.Q)) (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip o i 1000000000000000 c t) :
    Aisle (g:=g) j o (pitch j o i) (a+2*j.s.high) w t := by
  have ready := seed.ready
  have voted := seed.voted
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


  have span (X : ℤ) (near : Near j.s (pitch j o i) X 700) (u : Time) (done : u ≤ t)
      (base : Twelve.colony X (atCell j.A ⟨X,u⟩).toHead = o)
      (old : Mature (atCell j.A ⟨X,u⟩) (15000000*j.s.Q)) :
      u ≤ a+2*j.s.high+reachSpan j.s := by
    have prior := lt_of_not_ge (fun h => late X near u h done base old)
    apply le_trans prior.le
    unfold reachSpan
    exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num : (3000:Time) ≤ 10000000) zero_le) zero_le) _
  have wide : a+2*j.s.high+4*j.s.high ≤ w := by
    rw [add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ready.le
  have core : Stage.inside j.s i Curtain.radius := by
    have small : Curtain.radius ≤ 1000000000000000 := by decide
    unfold Stage.inside at mid ⊢
    omega
  refine ⟨start,stopW,span,?_,⟨dye,wide,dyedAt core mark⟩⟩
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
  obtain ⟨col,seen⟩ := Recent.shifted (l:=l) mid₀ safe (by rw [abs_le];omega) (le_self_add.trans seed.start)
  have site : l < j.s.Q := by unfold Stage.inside at side;omega
  exact ⟨col,seen,fun q h => (mark q h l site).1.live,
    (mark w ⟨le_self_add.trans start.le,le_rfl⟩ l site).2.1⟩



end BallotAt

namespace Route
variable (route : Route j e c X z x b)
include route

theorem edition (seed : BallotAt j e.x b c e.v a w dye scar)
    (shield : Recent.Shield j e.x c e.v scar)
    (f : Scalar.Symbols j.s) (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree)
    (away : Twenty.outside scar f.val) :
    Edition (g:=g) j e.x (Caller.offset j.s f k) (a+2*j.s.high) w e.v := by
  have mid := (shield.small.2 f away k).1
  obtain ⟨left,right⟩ := reachOffset j.s (Ribbon.receiver305 g).scale (Ribbon.receiver305 g).width
    f k mid
  obtain ⟨inside,safe⟩ := shield.2 f away k
  have quote : b ≤ a+2*j.s.high+585*halfRead j.s :=
    seed.quote.le.trans (add_le_add_left le_self_add _)
  have late (y : ℤ) (near : Near j.s (pitch j e.x (Caller.offset j.s f k)) y 700)
      (q : Time) (later : a+2*j.s.high+3000*(j.s.Q:Time)*j.s.high ≤ q) (done : q ≤ e.v) :=
    let col := seed.columns inside safe _ near
    route.threshold col.1 col.2 quote later done
  refine ⟨left,right,(Route.now e),seed.aisle late inside safe,?_,late,
    fun l site => (seed.voted l site).2⟩
  rw [mul_assoc 500]
  exact seed.low.trans (add_le_add_left le_self_add _)

end Route
end
end Gacs.Paper.Frontier.Cradle.Glass.Cone
