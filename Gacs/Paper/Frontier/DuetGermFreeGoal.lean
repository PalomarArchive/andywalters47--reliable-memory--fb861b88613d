module

public import Gacs.Paper.Frontier.DuetRidgeNarrow
public import Gacs.Paper.Time19.PressureInbound
public import Gacs.Paper.Frontier.DuetContinuity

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
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

variable {τ : ℕ → Time}

/-- Between the high poll and a real capture at a utility
coordinate, an inner germ cannot enter a new colour command. -/
def GermFree : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {i : ℕ} {a w t : Time},
    Patch (g:=g) j o (pitch j o i) a w t → (∀ k < j.s.Q, Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o k) w) →
    700 < i → (i:ℤ)+700 < center j.s → cohort j.r j.h o t →
    ∀ v ∈ Set.Icc w t, let x := pitch j o i
      let c := j.data x v
      c.kind = .germ → j.s.process ≤ posAge j x v →
      posAge j x v < j.s.process + Start.LiftSlot.elapsed ⟨j.s,c.core.val.addr.val,305⟩ → False

/-- Age window large enough for a support walk of 43 hops.
The upper endpoint stays below the poll. A shifted implementation
may use vacancies at the poll in place of high cells. -/
def Growing (j : MachineStage g) (x : ℤ) (v : Time) (n : ℕ) :=
  (j.data x v).kind = .germ ∧
  20000000*j.s.Q + 10*n ≤ posAge j x v ∧
  posAge j x v + 10*n < Rain.base j.s + 8000*j.s.Q

def Warm (j : MachineStage g) (x : ℤ) (w : Time) :=
  (j.data x w).kind = .vac ∨ (j.data x w).kind.live ∧
    ((j.data x w).kind = .member ∨ Rain.base j.s + 8000*j.s.Q ≤ posAge j x w)

/-- Either Purge demanded same-work support or the birth itself
read the inward donor. The chosen physical time can be simultaneous. -/
def Inward : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {x : ℤ} {a w t v : Time} {n : ℕ},
    Seventeen.Locus.Column j.A x a t →
    (∀ q ∈ Set.Icc a t, viewed j.A x q) → a+j.s.high < w → v ∈ Set.Icc w t →
    t ≤ a+reachSpan j.s → Warm (g:=g) j x w → Growing (g:=g) j x v (n+1) →
    ∃ d u, w < u ∧ u ≤ v ∧ v ≤ u+267*j.s.high ∧
      outward (atCell j.A ⟨x,v⟩) (!d) ∧
      (∀ q ∈ Set.Icc u v, (j.data x q).kind ≠ .member) ∧
      let y := Gap15.near j.A x d
      addrAt j.A ⟨y,u⟩ = addrAt j.A ⟨x,v⟩ + sign d ∧ Growing (g:=g) j y u n

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

