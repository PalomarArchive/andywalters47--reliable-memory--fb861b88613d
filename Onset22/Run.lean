module

public import Onset22.Grid

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Onset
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



/-- The first whole warm interval, with its low-side crossing pitch. -/
structure Interval (j : MachineStage g) (e : j.New) (b z q u a : Time) (i : ℕ) : Prop
    extends Strip j e b z q where
  early : start j q ≤ u
  first : u ≤ a
  inside : Dusk.Bulk j.s i
  low : 8*posAge j (pitch j e.x i) u ≤ j.s.Q+8000000
  warmAt : ∀ t ∈ Set.Icc u a, fullHeat j e.x t
  done : a ≤ e.v
  peakAt : peak j e.x a

namespace Interval
variable (f : Interval j e b z q u a i)
include f

theorem account : Pace.Account j e.x (pitch j e.x i) u e.v := by
  refine ⟨Pace.finalAge e f.init (bulk f.inside).site,?_⟩
  intro s seen
  have hot := seen.hot
  unfold Pace.threshold at hot
  have rate := f.toStrip.rate f.inside (f.early.trans seen.start) seen.finish
    ⟨seen.mem,by omega⟩
  refine ⟨?_,rate⟩
  by_contra! near
  have step := (rate u s seen.start seen.finish near.le le_self_add near.le).2.2.2
  have high := seen.bounds.1
  have low := f.low
  have width := stockWidth j
  unfold Pace.threshold at high
  omega

theorem available : u+130*Blank.cycleCost j < e.v := by
  obtain ⟨mem,hot⟩ := f.peakAt i f.inside
  exact lt_of_not_ge fun short =>
    f.account.exclude short (Pace.margin j) (s:=a) ⟨f.first,f.done,mem,hot⟩

theorem expiry (short : e.v ≤ b+j.s.next.high+129*Blank.cycleCost j) :
    u+100000000000000000*j.s.high ≤ b+j.s.next.high := by
  have late := f.available
  have price := Blank.reserveCost j
  have big := Span.wide j
  have pos := Damage.positive j.s
  rify at late short price big pos ⊢
  linarith only [late,short,price,big,pos]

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

theorem room : u+100000000000000000*j.s.high ≤ a := by
  by_contra! early
  have low := f.lowAge ⟨f.first,le_rfl⟩ early.le
  have high : Pace.threshold j.s ≤ posAge j (pitch j e.x i) a :=
    (f.peakAt i f.inside).2.trans (min_le_left _ _)
  have wide := stockWidth j
  unfold Pace.threshold at high
  omega

end Interval
end
end Gacs.Paper.Frontier.Cradle.Glass.Onset
