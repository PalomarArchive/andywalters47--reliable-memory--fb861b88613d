module

public import Spring22.Low
public import Spring22.Pick

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Spring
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
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain


/-- One edge pitch on an intact sweep suffices. The observer reserve
is used only at a single date inside that same sweep. -/
theorem phaseCandidate (strip : j.Intact o a r)
    (stop : r = clockDate j.s a (sweepCost j.s+8))
    (on : i < j.s.Q) (edge : 4*Phase.phase j (pitch j o i) a+8000000000048 ≤ j.s.Q)
    (safe : j.pitchGuard o a (r+900000000001*j.s.high))
    (reserve : ∀ v ∈ Set.Icc a (r+900000000001*j.s.high), Nineteen.reserve j.s j.L j.h o v) :
    ∃ k, a ≤ k ∧ k < r+900000000001*j.s.high ∧ candidate j.r j.h o k ∧ patient j.r j.h o k := by
  obtain ⟨k,ak,kr,cand,full⟩ := extendSpring strip stop on edge safe reserve
  exact ⟨k,ak,kr,cand,fun t early late =>
    full t early (late.trans (add_le_add_right (settle_cap j.s) _))⟩

/-- Start at a recovered cohort, keeping the real clock cutoff and
the physical departure test. No bound on an old stock date is required. -/
theorem phaseStamp (owner : LastOwner (g:=g) j o x b t)
    (recent : t ≤ b+2*j.s.next.high) (after : b ≤ a)
    (dry : j.clearBand o d t) (warm : d+10*j.s.high ≤ a)
    (stop : r = clockDate j.s a (sweepCost j.s+8))
    (done : r+900000000001*j.s.high ≤ t) (budget : r+900000000001*j.s.high ≤ b+j.s.next.high)
    (first : ∀ v ∈ Set.Icc a (a+3*j.s.high), Nineteen.cohort j.r j.h o v)
    (no : ¬Phase.HoldTest.departure j o a r)
    (on : i < j.s.Q) (edge : 4*Phase.phase j (pitch j o i) a+8000000000048 ≤ j.s.Q)
    (reserve : ∀ v ∈ Set.Icc a (r+900000000001*j.s.high), Nineteen.reserve j.s j.L j.h o v) :
    ∃ p, b ≤ p ∧ RecentStamp j o p t := by
  have safeFull := Break.pitch_guard dry warm done
  have safe : j.pitchGuard o a r := fun i hi v hv => safeFull i hi v ⟨hv.1,hv.2.trans le_self_add⟩
  have strip : j.Intact o a r := by
    refine ⟨?_,safe,Phase.HoldTest.hold safe first no⟩
    intro y reach z lo hi
    exact dry y reach z ((le_self_add.trans warm).trans_lt lo)
      (hi.trans (add_le_add_left (le_self_add.trans done) _))
  obtain ⟨k,ak,kr,cand,full⟩ := phaseCandidate strip stop on edge safeFull reserve
  obtain ⟨p,bp,pk,cap⟩ := relativeCapture owner (after.trans ak) (kr.le.trans budget) cand full
  exact ⟨p,bp,cap,pk.trans_lt (kr.trans_le done),recent.trans (add_le_add_left bp _)⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Spring
