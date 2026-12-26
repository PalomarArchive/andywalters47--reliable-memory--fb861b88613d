module

public import Gacs.Paper.Frontier.DuetNoErasure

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

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

/-- All of the observation strips are clean up to the stated
date. There may be direct damage later. -/
def Dry (j : MachineStage g) (o : ℤ) (u : Time) :=
  ∀ v ≤ u, ∀ i < j.s.Q, deepPast j.s j.L j.h (Nineteen.place j.s o i) v

def NoHit (j : MachineStage g) (o : ℤ) :=
  ∀ y z, ¬hitAt j.s j.L j.h o 0 false y z

def Registered : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {t a w : Time} {d : Bool} {m : Fin 2 → ℕ},
    FirstShield (g:=g) j o t m → j.startBirth → captures j.r j.h o t →
    Dry (g:=g) j o t → 2*j.s.high ≤ a → a+267*j.s.high < w →
    w ≤ t → t ≤ a+reachSpan j.s → Cradle.Splice.Voted j o a w d →
    Letters (g:=g) j o t (inkAt j o w) m

/-- A real hot nonmember on the original paid strip determines
the entire first word in the original mask. -/
def Hot (j : MachineStage g) (o : ℤ) (a t : Time) :=
  ∃ x q, a+534*(j.s.Q:Time)*j.s.high < q ∧ q ≤ t ∧
    Twelve.colony x (atCell j.A ⟨x,q⟩).toHead = o ∧
    Mature (atCell j.A ⟨x,q⟩) (768*j.s.Q)

def HotLetters : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {t a : Time} {m : Fin 2 → ℕ},
    FirstShield (g:=g) j o t m → j.startBirth → j.startNear o t → captures j.r j.h o t →
    NoHit (g:=g) j o → 2*j.s.high ≤ a → t ≤ a+reachSpan j.s →
    Hot (g:=g) j o a t → ∃ d, Letters (g:=g) j o t d m

/-- Early direct hit, two real print intervals. The separate
older-member history remains explicit. -/
def EarlyResult : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z v r : Time} {mask : Fin 2 → ℕ},
    FirstShield (g:=g) j o t mask →
    j.startBirth → j.startNear o t → captures j.r j.h o t → hitAt j.s j.L j.h o 0 false y z →
    z+1200*(j.s.Q:Time)*j.s.high < t →
    2*j.s.high ≤ v → t ≤ v+reachSpan j.s → v+267*j.s.high < r →
    r+40000*j.s.high = z →
    OlderRoute (g:=g) j o t ∨ ∃ d, Letters (g:=g) j o t d mask

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

