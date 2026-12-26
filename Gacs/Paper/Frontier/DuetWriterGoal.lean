module

public import Gacs.Paper.Frontier.CurtainPrior
public import Gacs.Paper.Frontier.RainGlassResidual
public import Gacs.Paper.Frontier.GlassPlate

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

open WorkBand WorkBand.Cycle
/-- No error allowance is spent lifting a newly printed symbol
through live uninterrupted conversions. -/
def IntactCodeGoal : Prop :=
  ∀ g (j : MachineStage g) {o : ℤ} {u w h : Time} {b : Bool},
    let a := Ribbon.receiver305 g
    Studio j o u w b → Two (a:=a) j o u w → Intact (a:=a) j o w h →
    Ribbon.encoded (p:=a.frame) (n:=j.n) a.scale
      (Nineteen.block j.s j.L j.h o h) (asleep j.s (inkAt j o w))

/-- A fresh uninterrupted conversion or a genuine completed
predecessor leaves a full codeword at capture. This is a sufficient
case, not a classification of all histories. -/
def OldWordGoal : Prop :=
  ∀ g (j : MachineStage g) (e : j.Task), j.startBirth →
    (Ordinary g j e.x e.u ∨ MailTime.Floor.renewed g j e.x e.u) →
    MailTime.Preserve.Exact (s:=j.s) (Ribbon.receiver305 g).scale
      (scanAt (Ribbon.receiver305 g) j e.x e.u)

end
end Gacs.Paper.Frontier.Cradle.Glass

