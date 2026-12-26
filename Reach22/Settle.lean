module

public import Reach22.Meter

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

namespace Before
variable (f : Before j e c X z x b E)
include f

theorem lateStock (chosen : StockEnd j e.x b E q n) (late : b+3000000000*j.s.high < q)
    (start : q+1+6600000000*j.s.high ≤ a)
    (limit : a ≤ q+1+3000000000000*j.s.high) (done : a ≤ E)
    (home : belonging j.A e.x (pitch j e.x n) a) :
    4*Phase.phase j (pitch j e.x n) a+8000000000048 ≤ j.s.Q := by
  have pos := Damage.positive j.s
  have old : Stock j e.x (pitch j e.x n) q (15000000*j.s.Q) := by
    rcases chosen.mark with early|old
    · rify at late early pos; linarith only [late,early,pos]
    exact old
  have ready := late.le
  have floor : 1000000002*j.s.high ≤ q :=
    (mul_le_mul_of_nonneg_right (by norm_num : (1000000002:Time) ≤ 3000000000)
      zero_le).trans (le_add_self.trans ready)
  obtain ⟨s,eq⟩ := exists_add_of_le floor
  rw [add_comm] at eq
  let r := s+2*j.s.high
  have sq : s ≤ q := le_self_add.trans eq.ge
  have rq : r ≤ q := by unfold r; rify at pos eq ⊢;linarith only [pos,eq]
  have qa : q ≤ a := le_self_add.trans (le_self_add.trans start)
  have past : b ≤ s := by
    rify at ready eq pos ⊢;linarith only [ready,eq,pos]
  have warm : 2*j.s.high ≤ s :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans (f.floor.trans past)
  have span : a ≤ s+100000000000000*j.s.high := by
    have high := Shoulder.unit j
    rify at high limit eq pos ⊢;linarith only [high,limit,eq,pos]
  have reach := span.trans (add_le_add_right (Debit.shortReach j) _)
  have cover := f.area.paid past (qa.trans done) warm (qa.trans reach)
  have sr : s ≤ r := le_self_add
  have row := f.area.paid (past.trans sr) done (warm.trans sr)
    (reach.trans (add_le_add_left sr _))
  refine Debit.wideAt f.route.init row chosen.site (rq.trans qa) (span.trans (add_le_add_left sr _))
    home ?_
  intro y near h range live
  apply False.elim
  refine Debit.excludesWide j cover old.home old.old ?_ live ?_ near
  · have left := range.1
    unfold r at left
    rify at left pos ⊢;linarith only [left,pos]
  have right := range.2
  unfold r at right
  rify at eq right pos ⊢;linarith only [eq,right,pos]

theorem low (chosen : StockEnd j e.x b E q n)
    (start : q+1+6600000000*j.s.high ≤ a)
    (limit : a ≤ q+1+3000000000000*j.s.high) (done : a ≤ E)
    (home : belonging j.A e.x (pitch j e.x n) a) :
    4*posAge j (pitch j e.x n) a+8000000000048 ≤ j.s.Q := by
  have ba := chosen.bq.trans (le_self_add.trans (le_self_add.trans start))
  rcases le_or_gt q (b+3000000000*j.s.high) with early|late
  · apply f.tiny chosen.site ba done home
    have one := Shoulder.unit j
    rify at limit early one ⊢
    linarith only [limit,early,one]
  have small := f.lateStock chosen late start limit done home
  change 4*min (posAge j (pitch j e.x n) a) (j.s.U-posAge j (pitch j e.x n) a)+8000000000048 ≤ j.s.Q at small
  have prior := f.age chosen.site ba done home
  have cap := Pace.capacity j
  have scale := Wake.computeScale j.s
  have spare := Glass.half j.s
  omega

theorem ready (chosen : StockEnd j e.x b E q n)
    (start : q+1+6600000000*j.s.high ≤ a)
    (limit : a ≤ q+1+3000000000000*j.s.high) (done : a ≤ E)
    (row : cohort j.r j.h e.x a) :
    members j.r j.h e.x a ∧ lowRow j.r j.h e.x a := by
  have ba := chosen.bq.trans (le_self_add.trans (le_self_add.trans start))
  have low := f.low chosen start limit done (Sprout.stamped row chosen.site)
  have young (i : ℕ) (on : i < j.s.Q) : (stateRow j.r j.h e.x a i).age.val < j.s.U-1 :=
    f.young ba done (Sprout.stamped row on)
  have work : members j.r j.h e.x a := by
    refine ⟨row.1,⟨row.1.1,?_⟩,row.2⟩
    intro p on
    change p+1 < j.s.Q at on
    rcases (row.1.1.2 p on).2.2.1 with agree|cut
    · exact agree.1
    have cross : straddle (s:=j.s) (stateRow j.r j.h e.x a p) (stateRow j.r j.h e.x a (p+1)) :=
      cut.crossing
    have left := young p (by omega)
    have right := young (p+1) on
    unfold straddle cutPair at cross
    omega
  refine ⟨work,?_⟩
  have site := chosen.site
  have mid : j.s.Q/2 < j.s.Q := by omega
  have close := pitch_distance (n:=j.s.Q/2+1) work.2.1 site _ mid (by omega) (by omega)
  change 4*(stateRow j.r j.h e.x a n).age.val+8000000000048 ≤ j.s.Q at low
  change 4*(stateRow j.r j.h e.x a (j.s.Q/2)).age.val ≤ 3*j.s.Q
  omega

/-- Separate sector sightings suffice to launch the low settled row
before the strike. No common terminal state is required at E. -/
theorem settle (pick : StockEnd j e.x b E q n) (room : q+1+3014000000000*j.s.high ≤ E)
    (seen : Sightings j e.x (q+1+3014000000000*j.s.high) E) :
    ∃ p, b ≤ p ∧ p < E ∧ candidate j.r j.h e.x p ∧ patient j.r j.h e.x p := by
  have base : b ≤ q+1 := pick.bq.trans le_self_add
  have band : SightBand (g:=g) j e.x (q+1) E :=
    ⟨f.area.later base,seen,f.floor.trans base,pick.stop,room,
      fun _ date _ here => f.paid (base.trans date.1) (date.2.trans room) here⟩
  obtain ⟨a,start,stop,row⟩ := band.patientCohort
  have pos := Damage.positive j.s
  have endAt : a+900000000001*j.s.high < E := by
    rify at stop room pos ⊢
    linarith only [stop,room,pos]
  have usable (v) (date : v ∈ Set.Icc a (a+900000000001*j.s.high)) :=
    f.ready pick (start.trans date.1) (date.2.trans stop) (date.2.trans endAt.le) (row v date)
  have reserve := f.reserve ((add_le_add_left base _).trans (start.trans le_self_add)) endAt.le
  obtain ⟨p,early,late,cand,_⟩ := Stage.WindowCost.LiveWindow.stamp (j:=j)
    reserve (usable _ ⟨le_self_add,le_rfl⟩).1
  have margin : a+settleSpan j.s ≤ p := by
    apply le_of_add_le_add_right
    refine le_trans ?_ late.le
    rw [add_assoc]
    refine add_le_add le_rfl ((add_le_add (settle_cap j.s) le_rfl).trans ?_)
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  refine ⟨p,base.trans (le_self_add.trans (start.trans (le_self_add.trans margin))),
    early.trans_lt endAt,cand,?_⟩
  intro h hp date
  exact usable h ⟨le_of_add_le_add_right (margin.trans date),hp.trans early⟩

theorem stamp (pick : StockEnd j e.x b E q n) (room : q+1+3014000000000*j.s.high ≤ E)
    (seen : Sightings j e.x (q+1+3014000000000*j.s.high) E) :
    ∃ t, b ≤ t ∧ RecentStamp j e.x t e.v := by
  obtain ⟨p,bp,pe,cand,full⟩ := f.settle pick room seen
  have offer := Blank.duration j
  have fee := Blank.reserveCost j
  have size := Span.wide j
  have pos := Damage.positive j.s
  have budget : p ≤ b+j.s.next.high := by
    have limit := pe.trans_le f.early
    rify at fee offer size pos limit ⊢
    linarith only [fee,offer,size,pos,limit]
  obtain ⟨t,bt,tp,cap⟩ := relativeCapture f.route.owner bp budget cand full
  exact ⟨t,bt,cap,tp.trans_lt (pe.trans_le f.done),
    f.route.recent.trans (add_le_add_left (le_self_add.trans (f.base.trans bt)) _)⟩

end Before
end
end Gacs.Paper.Frontier.Cradle.Glass.Reach
