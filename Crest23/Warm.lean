module

public import Centre22.Thrice
public import Crest23.Stamp

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Crest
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

open Shoulder (Pick)
open Spine.Passage.Chain



open Onset
/-- Take the last failed whole grid row. At its successor, the
failed pitch is occupied and has only just crossed the lower threshold. -/
theorem crossing (f : Strip j e b z q) (cold : ¬fullHeat j e.x ⌈start j q⌉₊)
    (late : start j q+1 ≤ a) (done : a ≤ e.v) (last : fullHeat j e.x a) :
    ∃ u i, start j q ≤ u ∧ u ≤ a ∧ Dusk.Bulk j.s i ∧
      8*posAge j (pitch j e.x i) u ≤ j.s.Q+8000000 ∧
      ∀ t ∈ Set.Icc u a, fullHeat j e.x t := by
  let P (n : ℕ) := start j q ≤ (n:Time) ∧ ¬fullHeat j e.x n
  let m := Nat.findGreatest P ⌊a⌋₊
  have ready : P ⌈start j q⌉₊ := ⟨Nat.le_ceil _,cold⟩
  have cap : (⌈start j q⌉₊:Time) ≤ a := (Nat.ceil_lt_add_one zero_le).le.trans late
  have prev : P m := Nat.findGreatest_spec (P:=P) (Nat.le_floor cap) ready
  have lt : m < ⌊a⌋₊ := by
    refine lt_of_le_of_ne (Nat.findGreatest_le (P:=P) _) ?_
    intro eq
    exact prev.2 (eq.symm ▸ (grid j e.x a).mp last)
  let u := (m:Time)+1
  have ua : u ≤ a := by
    have fit := (Nat.cast_le (α:=Time)).mpr (show m+1 ≤ ⌊a⌋₊ from lt)
    rw [Nat.cast_succ] at fit
    exact fit.trans (Nat.floor_le zero_le)
  have early : start j q ≤ u := prev.1.trans le_self_add
  have all (t : Time) (date : t ∈ Set.Icc u a) : fullHeat j e.x t := by
    apply (grid j e.x t).mpr
    by_contra no
    have mt : m+1 ≤ ⌊t⌋₊ := Nat.le_floor (by rw [Nat.cast_succ];exact date.1)
    have found : P ⌊t⌋₊ := ⟨prev.1.trans (Nat.cast_le.mpr (Nat.le_of_succ_le mt)),no⟩
    exact (Nat.not_succ_le_self m) (mt.trans (Nat.le_findGreatest (Nat.floor_mono date.2) found))
  have missing := prev.2
  unfold fullHeat at missing
  push Not at missing
  obtain ⟨i,inside,lost⟩ := missing
  have first := all u ⟨le_rfl,ua⟩ i inside
  have width : u ≤ (m:Time)+Pace.block j := add_le_add_right (Pace.unitBlock j) _
  obtain ⟨mem,_,mono,step⟩ := f.rate inside early (ua.trans done) first
    m u le_self_add (ua.trans done) width le_self_add width
  have low : ¬j.s.Q ≤ 8*Phase.phase j (pitch j e.x i) m := fun h => lost ⟨mem,h⟩
  have high := first.2
  change ¬j.s.Q ≤ 8*min (posAge j (pitch j e.x i) m) (j.s.U-posAge j (pitch j e.x i) m) at low
  change j.s.Q ≤ 8*min (posAge j (pitch j e.x i) u) (j.s.U-posAge j (pitch j e.x i) u) at high
  exact ⟨u,i,early,ua,inside,by omega,all⟩

/-- The first whole warm interval, with its low-side crossing pitch. -/
structure Warm (j : MachineStage g) (e : j.New) (b z q u a : Time) (i : ℕ) : Prop
    extends Strip j e b z q where
  early : start j q ≤ u
  first : u ≤ a
  inside : Dusk.Bulk j.s i
  low : 8*posAge j (pitch j e.x i) u ≤ j.s.Q+8000000
  warmAt : ∀ t ∈ Set.Icc u a, fullHeat j e.x t
  done : a ≤ e.v
namespace Warm
variable (f : Warm j e b z q u a i)
include f

theorem lowAge (date : t ∈ Set.Icc u a) (bound : t ≤ u+100000000000000000*j.s.high) :
    5*posAge j (pitch j e.x i) t ≤ j.s.Q := by
  have site := (bulk f.inside).site
  have safe := Break.pitch_guard f.clear
    (f.toStrip.warm.trans (le_self_add.trans f.early)) (date.2.trans f.done)
  have run : MemberRun j.A (pitch j e.x i) u t :=
    ⟨j.ground,date.1,fun _ d => (f.warmAt _ ⟨d.1,d.2.trans date.2⟩ i f.inside).1.2,
      safe i site⟩
  have width := Debit.broadWidth j
  have step := j.body_drift run (n:=100000000000000000)
    (by rw [Nat.cast_ofNat];exact bound) (by
      intro r d
      have hot := (f.warmAt r ⟨d.1,d.2.trans date.2⟩ i f.inside).2
      change j.s.Q ≤ 8*min (posAge j (pitch j e.x i) r) (j.s.U-posAge j (pitch j e.x i) r) at hot
      change posAge j (pitch j e.x i) r < j.s.U-1
      omega)
  change posAge j (pitch j e.x i) t ≤ posAge j (pitch j e.x i) u +
    2*100000000000000000+2 at step
  have low := f.low
  omega


/-- At least one of the three separated short windows has no exceptional
exit. Three exits would use one of the two sites twice under the same guard. -/
theorem window (space : u+100000000000000000*j.s.high ≤ a) :
    ∃ W, u ≤ W ∧ W ≤ u+30000000000000000*j.s.high ∧ ¬ExitIn j e.x W := by
  let next := u+4000000000000*j.s.high
  let last := u+8000000000000*j.s.high
  have pos := Damage.positive j.s
  by_cases first : ExitIn j e.x u
  case neg => exact ⟨u,le_rfl,le_self_add,first⟩
  by_cases second : ExitIn j e.x next
  case neg =>
    exact ⟨next,le_self_add,add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _,second⟩
  refine ⟨last,le_self_add,add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _,?_⟩
  rintro ⟨z',s₃,t₃,h₃,e₃⟩
  obtain ⟨x',s₁,t₁,h₁,e₁⟩ := first
  obtain ⟨y',s₂,t₂,h₂,e₂⟩ := second
  have lo₂ := h₂.1
  have lo₃ := h₃.1
  have hi₁ := h₁.2
  have hi₂ := h₂.2
  have hi₃ := h₃.2
  have out₁ := e₁.after
  have out₂ := e₂.after
  have ut := h₁.1.trans e₁.before.le
  unfold terminalSpan at hi₁ hi₂ hi₃
  unfold next at lo₂ hi₂
  unfold last at lo₃ hi₃
  have cap : s₃ ≤ u+100000000000000000*j.s.high := by
    rify at hi₃ pos ⊢;linarith only [hi₃,pos]
  refine Centre.thrice f.init e₁ e₂ e₃ ?_ ?_ ?_ (Break.pitch_guard f.clear
    (f.toStrip.warm.trans (le_self_add.trans (f.early.trans ut))) ((cap.trans space).trans f.done))
  · rify at hi₁ out₁ lo₂ pos ⊢;linarith only [hi₁,out₁,lo₂,pos]
  · rify at hi₂ out₂ lo₃ pos ⊢;linarith only [hi₂,out₂,lo₃,pos]
  rify at hi₃ ut pos ⊢;linarith only [hi₃,ut,pos]

end Warm

/-- Find a settled candidate inside the first warm stretch. Only
local room for PaidBand is needed, with no extra J margin. -/
theorem Warm.candidateAt (f : Warm j e b z q u a i)
    (space : u+100000000000000000*j.s.high ≤ a)
    (route : Spring.Route j e c X z x b) :
    ∃ p, u ≤ p ∧ p < u+100000000000000000*j.s.high ∧
      candidate j.r j.h e.x p ∧ patient j.r j.h e.x p := by
  obtain ⟨W,lo,hi,no⟩ := f.window space
  have start : q+1 ≤ W := le_self_add.trans (f.early.trans lo)
  have warm := f.toStrip.warm.trans start
  have pos := Damage.positive j.s
  have horizon : W+3014000000000*j.s.high ≤ e.v := by
    have stop := space.trans f.done
    rify at pos hi stop ⊢
    linarith only [pos,hi,stop]
  have band : PaidBand (g:=g) j e.x W e.v :=
    ⟨(Damage.checked_from f.clear).later warm,e.cap.1.2.2,Span.floor warm,
      fun _ date => f.spent _ ⟨start.trans date.1,date.2⟩,horizon,
      fun _ date _ mem => paid_if_no_exit no date mem⟩
  obtain ⟨r,left,right,row⟩ := band.patientCohort
  have ur := lo.trans (le_self_add.trans left)
  have rt : r ≤ W+3000000000000*j.s.high := le_self_add.trans right
  have within : r+900000000001*j.s.high < u+100000000000000000*j.s.high := by
    rify at pos hi rt ⊢
    linarith only [pos,hi,rt]
  have finish := within.le.trans space
  have reserve := route.reserve _ (f.toStrip.from_hit.trans (f.early.trans (ur.trans le_self_add)))
    (finish.trans f.done)
  have dates (s) (date : s ∈ Set.Icc r (r+900000000001*j.s.high)) : s ∈ Set.Icc u a :=
    ⟨ur.trans date.1,date.2.trans finish⟩
  obtain ⟨p,range,recorded,full⟩ := Dusk.found row
    (fun _ date _ on => (f.warmAt _ (dates _ date) _ on).2) (bulk f.inside).site
    (fun _ date => f.lowAge (dates _ date) (date.2.trans within.le)) reserve
  exact ⟨p,ur.trans range.1,range.2.trans_lt within,recorded,full⟩

theorem Warm.stamp (f : Warm j e b z q u a i)
    (space : u+100000000000000000*j.s.high ≤ a)
    (route : Spring.Route j e c X z x b)
    (budget : u+100000000000000000*j.s.high ≤ b+j.s.next.high) :
    ∃ t, b ≤ t ∧ RecentStamp j e.x t e.v := by
  obtain ⟨p,up,endAt,cand,full⟩ := f.candidateAt space route
  have bp := f.toStrip.from_owner.trans (f.early.trans up)
  obtain ⟨t,bt,tp,recorded⟩ := relativeCapture route.owner bp (endAt.le.trans budget) cand full
  have recent := route.recent.trans (add_le_add_left (le_self_add.trans (route.gap.trans bt)) _)
  exact ⟨t,bt,recorded,tp.trans_lt (endAt.trans_le (space.trans f.done)),recent⟩

theorem phase_at (f : Onset.Strip j e b z q) (route : Spring.Route j e c X z x b)
    (no : ∀ p, b ≤ p → RecentStamp j e.x p e.v → False)
    (cold : ¬fullHeat j e.x ⌈start j q⌉₊)
    (late : start j q+1 ≤ a) (done : a ≤ e.v) (budget : a ≤ b+j.s.next.high)
    (row : cohort j.r j.h e.x a) :
    ∃ k < j.s.Q, 4*Phase.phase j (pitch j e.x k) a+8000000000048 ≤ j.s.Q := by
  have width := stockWidth j
  by_contra! bad
  have warm : fullHeat j e.x a := by
    intro i h
    have site := (bulk h).site
    have := bad i site
    exact ⟨Sprout.stamped row site,by omega⟩
  obtain ⟨u,i,first,ua,inward,low,hot⟩ := crossing f cold late done warm
  have pass : Warm j e b z q u a i := ⟨f,first,ua,inward,low,hot,done⟩
  rcases le_total a (u+100000000000000000*j.s.high) with early|space
  · have small := pass.lowAge ⟨ua,le_rfl⟩ early
    have upper : Phase.phase j (pitch j e.x i) a ≤ posAge j (pitch j e.x i) a := min_le_left _ _
    have := bad i (bulk inward).site
    omega
  obtain ⟨t,bt,st⟩ := pass.stamp space route (space.trans budget)
  exact no _ bt st

end
end Gacs.Paper.Frontier.Cradle.Glass.Crest
