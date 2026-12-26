module

public import Phase22.Vertical

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Phase
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}

abbrev depth (j : MachineStage g) (y : ℤ) (i : ℕ) (t : Time) :=
  phase j ((ray j.s y true).place i) t

abbrev Line (j : MachineStage g) (o y : ℤ) (a : Time) (i : ℕ) (t : Time) (q : ℕ) :=
  Heir j.fields (ray j.s y true) o (startRim j.s a) i t q

structure Root (j : MachineStage g) (o y : ℤ) (a b : Time) (q : ℕ) (r : Time) : Prop where
  date : startRim j.s a < r
  stop : r ≤ b
  now : belonging j.A o ((ray j.s y true).place q) r
  intact : Seventeen.Locus.Column.unbroken j.A ((ray j.s y true).place q) (startRim j.s a) r

variable (w : RimTests j.A o y true a b) (span : b ≤ a+10000000000*j.s.high)
include w span

theorem track (h : Line j o y a i t q) (last : t ≤ b) (cap : q ≤ 43) :
    ∃ r, Root j o y a b q r ∧
      depth j y i t ≤ depth j y q r + (q-i)*20000000002 ∧
      depth j y q r ≤ depth j y i t + (q-i)*20000000002 := by
  induction h with
  | old date now intact =>
    exact ⟨_,⟨date,last,now,intact⟩,by simp,by simp⟩
  | @child i k t u v grant _ _ _ prev ih =>
    have ht := grant.prior.le.trans grant.latest
    obtain ⟨r,old,toR,fromR⟩ := ih (ht.trans last) cap
    have d := prev.distance.1
    have au : a ≤ u := le_self_add.trans grant.first.le
    have av : a ≤ v := au.trans grant.prior.le
    have col := w.columns i (by omega)
    have run := testRun w (i:=i) (by omega) av grant.latest last
      (fun z date => (grant.kept z date).2)
    have price := last.trans (span.trans (add_le_add_left av _))
    have fwd : depth j y i t ≤ depth j y i v + 20000000002 := piece run price
    have rev : depth j y i v ≤ depth j y i t + 20000000002 := priorPiece run price
    have eq : depth j y (i+1) u = depth j y i v := by
      have copy : phase j (Gap15.near j.A ((ray j.s y true).place i) true) u =
          depth j y i v :=
        congrArg dist (grant.grant.copy (j.table (Sprout.funds j)) col.width).2.2.2
      rw [w.back] at copy
      exact copy
    exact ⟨r,old,by omega,by omega⟩

theorem compareOld (left : Root j o y a b q u) (right : Root j o y a b q v)
    (ord : u ≤ v) (cap : q ≤ 43) :
    depth j y q u ≤ depth j y q v + 20000000002 ∧
    depth j y q v ≤ depth j y q u + 20000000002 := by
  have on : q ≤ 120 := by omega
  have start : a ≤ u := le_self_add.trans left.date.le
  have run := testRun w on start ord right.stop
    (through (w.columns q on) left.date right.stop left.now.2 right.intact)
  have price := right.stop.trans (span.trans (add_le_add_left start _))
  exact ⟨priorPiece run price,piece run price⟩

/-- Grant distances, the intervening old lifetime, then the grants in
    reverse. The time order of the two old observations is immaterial. -/
theorem spread (cap : q ≤ 43) (first : Line j o y a i u q) (early : u ≤ b)
    (second : Line j o y a k v q) (late : v ≤ b) :
    depth j y i u ≤ depth j y k v + 2000000000000 := by
  obtain ⟨r,one,go,_⟩ := track w span first early cap
  obtain ⟨t,two,_,back⟩ := track w span second late cap
  have old : depth j y q r ≤ depth j y q t + 20000000002 := by
    rcases le_total r t with d|d
    · exact (compareOld w span one two d cap).1
    exact (compareOld w span two one d cap).2
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Phase
