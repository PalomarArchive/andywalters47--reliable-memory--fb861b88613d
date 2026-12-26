module

public import Gacs.Paper.Frontier.DuetExisting
public import Gacs.Paper.Frontier.RainGlassDormant
public import Gacs.Paper.Frontier.RainGlassResidualGoal
public import Gacs.Paper.Frontier.CradleRead
public import Gacs.Paper.Frontier.DuetBirthDemand

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot
/-- Actual utility registers, with at most two pairs of adjacent symbols
unavailable. This mask is in the decoder's symbol coordinates. -/
def Letters (j : MachineStage g) (o : ℤ) (t : Time) (d : Bool) (m : Fin 2 → ℕ) :=
  let A := Ribbon.receiver305 g
  ∀ f : Scalar.Symbols j.s, Twenty.outside m f.val →
    ∀ k : Scalar.Bits j.s A.degree,
    let i := Caller.offset j.s f k
    (Caller.bank A.frame j.n (j.h (pitch j o i) t)).narrow
      (Slot.box Slot.util (Scalar.rail j.s f)) =
      Ribbon.symbols j.s A.scale (asleep j.s d) f k

def FirstLetters : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    Stage.evaluated Assembly.receiver g j →
    ∀ o t, j.startCapture o t → Entry j o t → ¬ Ordinary g j o t →
    ∃ d m, Letters (g:=g) j o t d m

def NewLetters : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.Born, ¬ Ordinary g j e.x e.v →
    ∃ d m, Letters (g:=g) j e.x e.v d m

/-- Here the two slots cannot be chosen independently of the later impact.
No hypothesis on the success of any work period is available here. -/
def StruckLetters : Prop :=
  ∀ (g : Goal) {j : MachineStage g} (e : j.Task),
    e.Struck → j.startBirth → ∀ s : Six.Schedule (completed e).window,
    ¬NotEarly e s → ¬Prior e → Demand g j e.x e.u →
    ∃ d m, Shield e s m ∧ Letters (g:=g) j e.x e.u d m

def LettersGoal : Prop :=
  (FirstLetters → EarlyRest) ∧ (NewLetters → LateRest) ∧ (StruckLetters → BirthDigits)

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

