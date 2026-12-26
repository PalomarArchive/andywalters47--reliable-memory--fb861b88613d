module

public import Crest23.Contact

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

/-- A trial records both the output date and the early marked read.
No assumption is made on occupancy between this trial and an earlier loss. -/
theorem trial (f : Onset.Strip j e b z q) (route : Spring.Route j e c X z x b)
    (no : ∀ p, b ≤ p → RecentStamp j e.x p e.v → False)
    (cold : ¬fullHeat j e.x ⌈Onset.start j q⌉₊)
    (long : b+9000000*halfRead j.s < e.v)
    (late : Onset.start j q+1 ≤ w) (early : w ≤ b+2000000*halfRead j.s) :
    ∃ i u v m, (i = j.s.Q/2 ∨ i = j.s.Q/2+400) ∧ Debit.Loss j e.x i u v ∧
      w ≤ m ∧ m ≤ u ∧ v ≤ w+900000*halfRead j.s ∧
      m ≤ w+3500000000000*j.s.high ∧
      ∀ c < j.s.Q, (c = j.s.Q/2 ∨ c = j.s.Q/2+400) → ∀ n < 2*j.s.Q,
        Recall.Mark j e.x (pitch j e.x c) u n →
        Recall.Mark j e.x (pitch j e.x c) m (max n j.s.Q) := by
  have pos := Damage.positive j.s
  have wide := Span.wide j
  have cost : w+900000*halfRead j.s ≤ b+9000000*halfRead j.s := by
    rify at wide pos early ⊢;linarith only [wide,pos,early]
  have horizon : w+3014000000000*j.s.high ≤ e.v := by
    apply le_trans _ (cost.trans long.le)
    rify at wide pos ⊢;linarith only [pos,wide]
  by_cases exit : ExitIn j e.x w
  · obtain ⟨y,u,v,dates,event⟩ := exit
    obtain ⟨i,one,mem⟩ := Centre.central event
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    have endAt := dates.2
    have out := event.after
    unfold terminalSpan at endAt
    refine ⟨i,u,v,u,mem,one,dates.1,le_rfl,?_,?_,fun _ _ _ _ _ m => m.change rfl (le_max_left _ _)⟩
    · rify at out wide pos endAt ⊢;linarith only [out,wide,pos,endAt]
    · rify at pos endAt ⊢;linarith only [pos,endAt]
  have first : Onset.start j q ≤ w := le_self_add.trans late
  have start : q+1 ≤ w := le_self_add.trans first
  have warm := f.warm.trans start
  have band : PaidBand (g:=g) j e.x w e.v :=
    ⟨(Damage.checked_from f.clear).later warm,e.cap.1.2.2,Span.floor warm,
      fun _ date => f.spent _ ⟨start.trans date.1,date.2⟩,horizon,
      fun _ date _ mem => paid_if_no_exit exit date mem⟩
  obtain ⟨a,wa,top,row⟩ := band.cohort
  have began : w ≤ a := le_self_add.trans wa
  have limit : a ≤ w+3000000000000*j.s.high := le_self_add.trans top
  have price := sweep_price limit
  let r := clockDate j.s a (ticks j.s+8)
  have ar : a ≤ r := le_self_add
  have done : r+900000000001*j.s.high ≤ e.v := price.trans (cost.trans long.le)
  have paid : r+900000000001*j.s.high ≤ b+j.s.next.high :=
    price.trans (cost.trans (add_le_add_right (budget j) _))
  have after := first.trans began
  obtain ⟨i,on,small⟩ := phase_at f route no cold (late.trans began)
    (ar.trans (le_self_add.trans done)) (ar.trans (le_self_add.trans paid)) (row a ⟨le_rfl,le_self_add⟩)
  have forced : Phase.HoldTest.departure j e.x a r := by
    by_contra miss
    have recent := route.recent.trans (add_le_add_left (le_self_add.trans route.gap) _)
    obtain ⟨p,bp,stamp⟩ := phaseStamp route.owner recent (f.from_owner.trans after) f.clear
      (warm.trans began) rfl done paid row miss on small
      (fun _ date => route.reserve _ (f.from_hit.trans (after.trans date.1)) (date.2.trans done))
    exact no _ bp stamp
  obtain ⟨i,u,v,near,loss,au,vr,mark⟩ := contact f.clear (warm.trans began)
    (le_self_add.trans done) on small forced
  refine ⟨i,u,v,_,near,loss,began.trans (le_min au le_self_add),min_le_left _ _,
    vr.trans (le_self_add.trans price),(min_le_right _ _).trans ?_,fun c on near n small m =>
      (mark c on near n small m).change rfl (le_max_right _ _)⟩
  rify at limit pos ⊢;linarith only [limit,pos]
end
end Gacs.Paper.Frontier.Cradle.Glass.Crest
