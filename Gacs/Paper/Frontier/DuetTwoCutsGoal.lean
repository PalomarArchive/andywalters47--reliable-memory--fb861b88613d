module

public import Gacs.Paper.Frontier.DuetTwoBanks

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

variable {y : ℤ}
/-- Pay for the actual circuit, including its launch step. The remaining
part of the 512Q window just preserves the result. -/
def launch (s : Level) (l : Fin 3) := Rain.base s + 5*(l.val*(512*s.Q))
def commit (s : Level) (l : Fin 3) := launch s l + 5*(347*s.Q)

def BeforeCut (j : MachineStage g) (o : ℤ) (r : Time) (l : Fin 3) :=
  ∀ i < j.s.Q, commit j.s l ≤ posAge j (pitch j o i) r

def AfterCut (j : MachineStage g) (o : ℤ) (z : Time) (l : Fin 3) :=
  ∀ i < j.s.Q, posAge j (pitch j o i) (z+288*j.s.high) < launch j.s l

/-- An actual in-ballot hit cannot split the gate windows of two
different passes. BeforeCut records only the high endpoint, not a
claim of correct execution or that the phase has already been entered. -/
def TwoCuts : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z v r : Time},
    j.startNear o t → captures j.r j.h o t → hitAt j.s j.L j.h o 0 false y z →
    z+1200*(j.s.Q:Time)*j.s.high < t →
    2*j.s.high ≤ v → t ≤ v+reachSpan j.s → v+267*j.s.high < r →
    r+40000*j.s.high = z →
    OlderRoute (g:=g) j o t ∨
    ∃ w d, w+1033*(j.s.Q:Time)*j.s.high = t ∧
      Ink (g:=g) j o v r d ∧ Ink (g:=g) j o (z+20*j.s.high) w d ∧
      (∀ k < j.s.Q, Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o k) w) ∧
      ∃ l m : Fin 3, l ≠ m ∧ ∀ h, h = l ∨ h = m →
        BeforeCut (g:=g) j o r h ∨ AfterCut (g:=g) j o z h

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

