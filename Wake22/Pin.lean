module

public import Twin22.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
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


variable {g : Goal}

namespace Wake
open Shoulder (digit)

/-- Size of the process band measured in physical age increments. -/
def scale (s : Level) : ℕ := s.plan.R * s.next.P * s.Q

def limit (s : Level) : ℕ := s.process + 300000000*s.next.P*s.Q

/-- A real protected input-output change, priced at the actual read q. -/
def Active (j : MachineStage g) (e : j.New) (c b : Time) : Prop :=
  ∃ (f : Scalar.Symbols j.s) (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree) (q r : Time),
    let i := Caller.offset j.s f k
    let y := pitch j e.x i
    let d := Scalar.rail j.s f
    let age := posAge j y q
    Stage.inside j.s i 1000000000000000 ∧ j.cleanStrip e.x i 1000000000000000 c e.v ∧
    switch j.h y r ∧ r ≤ e.v ∧ PhysicalRead j.A y q r ∧ b ≤ q ∧
    belonging j.A e.x y q ∧ j.s.compute ≤ age ∧ age < limit j.s ∧
    (digit j y r Slot.hold d ≠ digit j y q Slot.hold d ∨
     digit j y r Slot.util d ≠ digit j y q Slot.util d) ∧
    (scale j.s : Time)*j.s.high ≤ 12000*halfRead j.s + 200000*(q-b)

end Wake

/-- The exact residual test uses a dated book or any recent capture
    before the owner, without requiring that capture to be last. -/
def Wake (j : MachineStage g) (e : j.New) : Prop :=
  ∃ x b c, LastOwner (g:=g) j e.x x b e.v ∧
    ((e.v ≤ b+Blank.cycleCost j ∧ c = bookStart j e.v) ∨ (RecentStamp j e.x c e.v ∧ c < b)) ∧
    ¬Wake.Active j e c b

def WakePrint : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → Wake j e → sealedRead (g:=g) j e

abbrev WakeRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → sealedRead (g:=g) j e

def WakeCheck : Prop := WakePrint ∧ (WakeRest → TwinRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
