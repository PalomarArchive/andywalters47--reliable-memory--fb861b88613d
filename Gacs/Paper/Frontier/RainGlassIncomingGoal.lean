module

public import Gacs.Paper.Frontier.RainGlassSigned
public import Gacs.Paper.Frontier.InstalledCore

/-! Pin the two birth callers before play at this level. Use only their actual guard and the accepted physical switch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}
open WorkBand.Cycle
abbrev MachineStage (g : Goal) := Stage (Assembly.receiver.design g) g.val

/-- The two actual demands of localPeriod and the boot step. Neither
branch assumes the reliability of a stage beyond the current one. -/
def Demand (g : Goal) (j : MachineStage g) (x : ℤ) (v : Time) :=
  j.startCapture x v ∨
  ∃ a, Twenty.guarded j.r j.h x a false ∧ newborn j.r j.h x a v ∧ found j.r j.h x v

def DateGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth →
    ∀ x v, Demand g j x v → Entry j x v

def Witness (g : Goal) (j : MachineStage g) (x : ℤ) (v : Time) :=
  let a := Ribbon.receiver305 g
  ∃ b t u, Studio j x t u b ∧ Two (a:=a) j x t u ∧ Road (a:=a) j x u v

/-- Physical work still to be shown. The omitted damaged intervals
here are paid on the retention side. A strike within a print that does
not admit an intact Studio needs a separate, struck-strip argument. -/
def Dry (g : Goal) (j : MachineStage g) (x : ℤ) (v : Time) :=
  ∀ i < j.s.Q, ∀ t ≤ v, j.h (pitch j x i) t ∉ j.L.L.bad

def DryGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ x v, Demand g j x v → Entry j x v → Dry g j x v → Witness g j x v

def ScarGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ x v, Demand g j x v → Entry j x v → ¬Dry g j x v → ∃ b, signedAt g j x v b

def PrePlayGoal : Prop :=
  DryGoal → ScarGoal → Ignition.Printed ∧
    ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
      ∀ e : j.Born, Newborn.Impression j e

end
end Gacs.Paper.Frontier.Cradle.Glass

