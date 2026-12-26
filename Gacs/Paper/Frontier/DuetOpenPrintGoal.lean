module

public import Gacs.Paper.Frontier.DuetEarlyBallot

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

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

/-- An actual invocation of the writer, with clear calls at the
protected utility digits through the physical capture. No assumed
read or retained contents. -/
def OpenPrint (e : j.Task) (s : Six.Schedule (completed e).window)
    (w : Time) (dye : Bool) (m : Fin 2 → ℕ) :=
  LocalBallot e w dye ∧ w ≤ e.u ∧ Shield e s m ∧
    ∀ f : Scalar.Symbols j.s, Twenty.outside m f.val →
    ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
    let x := pitch j e.x (Caller.offset j.s f k)
    ∀ v ∈ Set.Ioc w e.u, viewed j.A x v

def EarlyPrint : Prop :=
  ∀ {g : Goal} {j : MachineStage g} (e : j.Task), e.Struck → j.startBirth →
    ∀ s : Six.Schedule (completed e).window, ¬NotEarly e s → e.u ≤ j.s.next.high →
    ∃ w d m, OpenPrint e s w d m ∧
      Letters (g:=g) j e.x w (inkAt j e.x w) m

def EarlyDigits : Prop :=
  ∀ {g : Goal} {j : MachineStage g} (e : j.Task), e.Struck → j.startBirth →
    ∀ s : Six.Schedule (completed e).window, ¬NotEarly e s → e.u ≤ j.s.next.high →
    ¬Prior e → Demand g j e.x e.u →
    ∃ d m, Shield e s m ∧ Letters (g:=g) j e.x e.u d m

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

