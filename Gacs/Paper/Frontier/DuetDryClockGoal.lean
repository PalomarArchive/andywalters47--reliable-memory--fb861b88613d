module

public import Gacs.Paper.Frontier.DuetLongShelter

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

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}

/-- A short enough time to rule out a *new* compute phase, with
no short survey required from the old poll to the actual capture. -/
def ThroughCompute : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {a w t b : Time} {d : Bool}
      {mask : Fin 2 → ℕ}, FirstShield (g:=g) j o t mask → Dry (g:=g) j o t →
    j.startBirth → LastOwner (g:=g) j o x b t → cohort j.r j.h o t →
    2*j.s.high ≤ a → a+267*j.s.high < w → w+1033*(j.s.Q:Time)*j.s.high = b →
    b = a+1200*(j.s.Q:Time)*j.s.high → Cradle.Splice.Voted j o a w d →
    t < w+(j.s.compute:Time)*j.s.low → Letters (g:=g) j o t (inkAt j o w) mask

/-- The counter proof uses only the protection of the home body.
An arbitrary issued germ outside the away-facing end is excluded
by the actual direction of its parent. -/
def GermClock : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {t : Time}, j.startBirth →
    Dry (g:=g) j o t → (j.data x t).kind = .germ →
    innerAddr j.s (addrAt j.A ⟨x,t⟩) →
    Twelve.colony x (atCell j.A ⟨x,t⟩).toHead = o →
    ((Twelve.p₁*posAge j x t:ℕ):Time)*j.s.low ≤ t

def OldArm (j : MachineStage g) (o x : ℤ) (b : Time) :=
  ∃ y q, q+500*(j.s.Q:Time)*j.s.high = b ∧
    (j.data x q).kind = .growth y ∧
    Twelve.colony x (atCell j.A ⟨x,q⟩).toHead = o ∧
    Mature (atCell j.A ⟨x,q⟩) (768*j.s.Q)

def DryLetters : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {t : Time} {m : Fin 2 → ℕ},
    FirstShield (g:=g) j o t m → j.startBirth → j.startNear o t → captures j.r j.h o t →
    NoHit (g:=g) j o →
    (∃ d, Letters (g:=g) j o t d m) ∨
      ∃ x b, LastOwner (g:=g) j o x b t ∧ OldArm (g:=g) j o x b

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

