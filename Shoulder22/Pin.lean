module

public import Native22.Result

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
namespace Shoulder
abbrev digit (j : MachineStage g) (x : ℤ) (u : Time) (slot : ℕ) (d : Bool) :=
  (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h x u)).narrow (Slot.box slot d)

/-- A real update to one protected utility digit. The physical input and
    paid column remain available for following its age or its Hold bit. -/
def Premature (j : MachineStage g) (e : j.New) (c z b : Time) : Prop :=
  ∃ (a w : Time) (f : Scalar.Symbols j.s) (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree)
      (q v : Time),
    let i := Caller.offset j.s f k
    let y := pitch j e.x i
    let d := Scalar.rail j.s f
    let age := posAge j y q
    a+584*halfRead j.s = b ∧ w = a+halfRead j.s ∧
    Stage.inside j.s i 1000000000000000 ∧ j.cleanStrip e.x i 1000000000000000 c e.v ∧
    Edition (g:=g) j e.x i (a+2*j.s.high) w e.v ∧
    z+100000000000000*j.s.high < q ∧ b ≤ q ∧ v ∈ Set.Ioc w e.v ∧
    switch j.h y v ∧ PhysicalRead j.A y q v ∧ q+j.s.low/4 ≤ v ∧
    belonging j.A e.x y q ∧ j.s.compute ≤ age ∧
    digit j y v Slot.util d ≠ digit j y q Slot.util d ∧
    (100000000*j.s.Q < min age (j.s.U-age) ∨
      (age = j.s.U-1 ∧ digit j y q Slot.hold d ≠ digit j y q Slot.util d))

/-- Only membership at the terminal age is excluded, with no condition
    on the call, the role at any other time or the contents of the word. -/
def Terminal (j : MachineStage g) (e : j.New) (z b : Time) : Prop :=
  ∃ y q, z+50*j.s.high ≤ q ∧ q ≤ b+1210*halfRead j.s ∧
    belonging j.A e.x y q ∧ posAge j y q = j.s.U-1
end Shoulder

variable (j : MachineStage g)
def Shoulder (e : j.New) : Prop :=
  ∃ c X z x b, LastStamp j e.x c e.v ∧ Damage.Cluster j e.x c e.v X z ∧
    LastOwner (g:=g) j e.x x b e.v ∧ c < b ∧
    b ≤ z+2000000*j.s.high ∧
    ((e.v ≤ b+1300*halfRead j.s ∧ ¬Shoulder.Premature j e c z b) ∨
      (b+1300*halfRead j.s < e.v ∧ 16*z ≤ 16*b+halfRead j.s ∧ ¬Shoulder.Terminal j e z b))

def ShoulderPrint : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → Shoulder j e → sealedRead (g:=g) j e

abbrev ShoulderRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → sealedRead (g:=g) j e

def ShoulderCheck : Prop := ShoulderPrint ∧ (ShoulderRest → NativeRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
