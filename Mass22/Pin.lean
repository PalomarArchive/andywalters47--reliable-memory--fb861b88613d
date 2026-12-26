module

public import Provenance22.Result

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

namespace Mass

def count (s : Level) := s.Q/1000000000000000

def slot (s : Level) (r : Time) (k : ℕ) :=
  r+60000000*s.high+(k:Time)*(4000000000000*s.high)

/-- The exit retains the unusual physical cause and the exact
dates. The mark is on the initial row at r, at the same pitch. -/
structure Record (j : MachineStage g) (o : ℤ) (r : Time) (k i : ℕ) (u v : Time) : Prop where
  date : u ∈ Set.Icc (slot j.s r k) (slot j.s r k+terminalSpan j.s)
  event : ExceptionalExit j o (pitch j o i) u v
  loss : Debit.Loss j o i u v
  mark : ∃ n, 2*n < j.s.Q ∧ Recall.Mark j o (pitch j o i) r n
  early : v < slot j.s r k+3014000000001*j.s.high
  close : 250*v < 250*r+halfRead j.s
  first : k < 22 → v < r+87014060000001*j.s.high

def Family (j : MachineStage g) (o : ℤ) (r : Time) : Prop :=
  ∃ (i : Fin (count j.s) → ℕ) (u v : Fin (count j.s) → Time),
    Function.Injective i ∧ StrictMono u ∧ StrictMono v ∧
    (∀ k l, k < l → v k < u l) ∧
    ∀ k, Record j o r k.val (i k) (u k) (v k)

end Mass

/-- A late gap forces a large family of distinct exceptional
losses, all charged to the same exact candidate. -/
def Mass (j : MachineStage g) (e : j.New) : Prop :=
  ∀ c r, LastStamp j e.x c e.v → FirstGap j e.x c r e.v →
    candidate j.r j.h e.x r ∧ ∀ X z, Damage.Hit j e.x c e.v X z →
      (16*r ≤ 16*z+halfRead j.s ∧ RetirementHit j e.x c r e.v) ∨
      (16*z+halfRead j.s < 16*r ∧ Mass.Family j e.x r)

def MassGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → ¬Recall j e → ¬Dawn j e → SpanWindow j e → ¬Onset j e → Delay j e → ¬Reach j e → ¬Cross j e → ¬Passage j e → Blackout j e → Provenance j e → Mass j e

abbrev MassRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → ¬Recall j e → ¬Dawn j e → SpanWindow j e → ¬Onset j e → Delay j e → ¬Reach j e → ¬Cross j e → ¬Passage j e → Blackout j e → Provenance j e → Mass j e → sealedRead (g:=g) j e

def MassCheck : Prop := MassGoal ∧ (MassRest → ProvenanceRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
