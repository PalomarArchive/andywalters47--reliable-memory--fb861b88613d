module

public import Wait.Swept

/-! CLAUDE_1, 22 December 2026. §17.5 → §19.5. Between a cold anchored
candidate and a later full-aged row there is a capture. No bound of the size
of `length` is needed: the later row itself is the peak. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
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
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E T : Time}
    {i k n m : ℕ}

theorem Strip.between (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ p)
    (cold : ¬Onset.fullHeat j o ⌈p⌉₊) (late : p+1 ≤ a) (done : a ≤ E)
    (peak : Onset.peak j o a) (gate : z ≤ p) (anchor : Nineteen.anchor j.r j.h o z)
    (entry : candidate j.r j.h o z) (near : a ≤ z+j.s.next.high) :
    ∃ c, z ≤ c ∧ c ≤ a ∧ captures j.r j.h o c := by
  obtain ⟨u,i,pu,ua,inside,low,all⟩ := f.cross early cold late done peak
  have path : Interval j o d w E u a i := ⟨f,early.trans pu,ua,inside,low,all,done,peak⟩
  obtain ⟨v,uv,va,cand,settle⟩ := path.candidateAt
  have stop : v ≤ a := va.le.trans path.room
  obtain ⟨c,zc,cv,stamp,_⟩ := Nineteen.first_packet j.gridline entry anchor
    (gate.trans (pu.trans uv)) (stop.trans near) cand settle
  exact ⟨c,zc,cv.trans stop,stamp⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Strip.between
