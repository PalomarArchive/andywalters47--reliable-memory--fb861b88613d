module

public import Spring22.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Rent
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Control
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {s : Level} {k : ℕ}

def reserve (s : Level) := 1000000000000000*s.Q

def nearMark (i : Ten.Input (Control.S s)) : Prop :=
    (i.center.2.kind = .latent ∧ ∃ d, Seventeen.offer (Control.read i) d ∧
      (i.side d).2.core.val.doomed = true ∧ Stage.edgeAge (reserve s) (i.side d).2.core.val.age)
    ∨ (i.center.2.kind = .member ∧ i.center.2.core.val.doomed = false ∧
      doomPhase s i.center.2.core.val.age.val ∧ Stage.edgeAge (reserve s) i.center.2.core.val.age ∧
      ∃ d, grantsBit i doomTrack d ∧ (i.side d).2.core.val.doomed = true)

end
end Gacs.Paper.Frontier.Cradle.Glass.Rent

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

/-- Import of a short retirement mark, retaining the actual input
and the resulting marked member at its home address. -/
def ShortImport (j : MachineStage g) (o : ℤ) (b : Time) : Prop :=
  ∃ i < j.s.Q, ∃ u v, let y := pitch j o i
    b-2*j.s.high < v ∧ v ≤ b+80000000000000*halfRead j.s ∧
    PhysicalRead j.A y u v ∧ belonging j.A o y v ∧
    (j.data y v).core.val.doomed = true ∧ Phase.phase j y v ≤ Rent.reserve j.s ∧
    Rent.nearMark (j.readControl y u)

/-- The same eligible lower date and suffix as Spring, with only
the physical mark import left as an obstruction. -/
def Debit (j : MachineStage g) (e : j.New) : Prop :=
  ∃ x b c X z, LastOwner (g:=g) j e.x x b e.v ∧ Damage.Cluster j e.x c e.v X z ∧
    4*j.s.high < c ∧ c+200010*j.s.high ≤ b ∧ e.v ≤ c+2*j.s.next.high ∧
    b ≤ z+2000000*j.s.high ∧ 16*z ≤ 16*b+halfRead j.s ∧
    (∀ p, b ≤ p → ¬RecentStamp j e.x p e.v) ∧ ¬ShortImport j e.x b

def DebitPrint : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → Debit j e → sealedRead (g:=g) j e

abbrev DebitRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → sealedRead (g:=g) j e

def DebitCheck : Prop := DebitPrint ∧ (DebitRest → SpringRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
