module

public import Span22.Slots

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Span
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
open Spine

open Shoulder (Pick)
open Spine.Passage.Chain


variable {m : ℕ}

/-- A repeated label forces membership at the earlier loss output. -/
theorem distinct (init : j.startBirth) (dry : j.clearBand o d t) (warm : d+10*j.s.high ≤ w)
    (spent : Spent (g:=g) j o w t) (row : cohort j.r j.h o t)
    (room : w+2*BreakCost j.s ≤ t)
    (one : Record j o w k i u v) (two : Record j o w n m a b)
    (lt : k < n) (eq : code j.s i k = code j.s m n) : False := by
  obtain ⟨rfl,same⟩ := same_code one.event.site two.event.site one.bound two.bound eq
  have span := one.separated two lt
  have late := two.late room
  have wv : w ≤ v := le_self_add.trans one.early
  apply one.event.gone
  rcases same with inside|block
  · exact (prior init dry warm spent row inside two.event one.early span
      (le_self_add.trans late) (two.long wv)).2
  exact (shortPrior init dry (warm.trans wv) two.event span late (one.close two block)).2

theorem launch_slot (init : j.startBirth) (dry : j.clearBand o d t)
    (warm : d+10*j.s.high ≤ w) (spent : Spent (g:=g) j o w t)
    (row : cohort j.r j.h o t) (room : w+2*BreakCost j.s ≤ t) :
    ∃ W, w+20000000000*j.s.high ≤ W ∧ W ≤ w+BreakCost j.s ∧ ¬ExitIn j o W := by
  by_contra absent
  have select (k : Fin (2*j.s.Q+1)) : ∃ i u v, Record j o w k.val i u v := by
    have bound : k.val ≤ 2*j.s.Q := Nat.le_of_lt_succ k.isLt
    have hit : ExitIn j o (slot j.s w k.val) := by
      by_contra no
      exact absent ⟨slot j.s w k.val,le_self_add,within j bound,no⟩
    obtain ⟨y,u,v,date,event⟩ := hit
    obtain ⟨i,site,rfl⟩ := Cradle.Splice.spot event.here
    exact ⟨i,u,v,bound,date,site,event.called,event.here,event.gone,event.ending,event.doomed⟩
  choose i u v recd using select
  let tag : Fin (2*j.s.Q+1) → Fin (labels j.s) := fun k =>
    ⟨code j.s (i k) k.val,code_lt (recd k).event.site (recd k).bound⟩
  apply too_many j tag
  intro k n eq
  have codeEq : code j.s (i k) k.val = code j.s (i n) n.val := congrArg Fin.val eq
  rcases lt_trichotomy k.val n.val with lt|same|gt
  · exact (distinct init dry warm spent row room (recd k) (recd n) lt codeEq).elim
  · exact Fin.ext same
  exact (distinct init dry warm spent row room (recd n) (recd k) gt codeEq.symm).elim

/-- A three-dwell launch from just twice the break cost. No hypothesis
involving the next level's dwell time is needed for the launch. -/
theorem launch (init : j.startBirth) (dry : j.clearBand o d t)
    (warm : d+10*j.s.high ≤ w) (spent : Spent (g:=g) j o w t)
    (row : cohort j.r j.h o t) (room : w+2*BreakCost j.s ≤ t) :
    ∃ W, SpanLaunch j o w W := by
  obtain ⟨W,lower,upper,no⟩ := launch_slot init dry warm spent row room
  have wW : w ≤ W := le_self_add.trans lower
  have start := warm.trans wW
  have space : W+3014000000000*j.s.high ≤ t := by
    have size := Break.reserve j
    rify at size upper room ⊢
    linarith only [size,upper,room]
  have band : PaidBand (g:=g) j o W t :=
    ⟨(Damage.checked_from dry).later start,row,floor start,
      fun _ date => spent _ ⟨wW.trans date.1,date.2⟩,space,
      fun _ date _ mem => paid_if_no_exit no date mem⟩
  obtain ⟨a,lo,hi,actual⟩ := band.cohort
  exact ⟨W,lower,upper,no,a,lo,le_self_add.trans hi,actual⟩

theorem necessary (init : j.startBirth) (breaks : Break j e) : SpanWindow j e := by
  intro d w dry warm spent recent enough
  have current := e.cap
  have row := (current.2.1 e.v le_rfl le_self_add).1.cohort
  have price := Stage.break_four j.s (Ribbon.receiver305 g).margins.smallGap
  have room : w+2*BreakCost j.s ≤ e.v := by
    refine le_trans (add_le_add_right ?_ _) enough
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans price
  obtain ⟨W,paid⟩ := launch init dry warm spent row room
  have wW : w ≤ W := le_self_add.trans paid.1
  have endAt : W+j.s.next.high ≤ e.v+BreakCost j.s := by
    have upper := paid.2.1
    rify at upper enough ⊢
    linarith only [upper,enough]
  have answer := breaks d W dry (warm.trans wW) (recent.trans (add_le_add_left wW _))
    endAt (fun _ date => spent _ ⟨wW.trans date.1,date.2⟩)
  exact ⟨W,paid,answer.resolve_left paid.2.2.1⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Span
