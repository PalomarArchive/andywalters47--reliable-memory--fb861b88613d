module

public import Gacs.Paper.Frontier.DuetRidgeCovered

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

/-- The only two physical threats still under consideration, after
the poll. Earlier retained reads and foreign membership are excluded. -/
def Risk (j : MachineStage g) (x : ℤ) (q t : Time) :=
  let c := j.data x q
  (c.kind = .latent ∧ (j.data x t).kind = .vac) ∨
  (c.kind = .germ ∧ innerAddr j.s c.core.val.addr.val ∧
    j.s.process ≤ posAge j x q ∧
    posAge j x q < j.s.process + Start.LiftSlot.elapsed ⟨j.s,c.core.val.addr.val,305⟩ ∧
    Start.LiftSlot.finalCall ⟨j.s,c.core.val.addr.val,305⟩ (posAge j x q-j.s.process))

def Quiet (j : MachineStage g) (o : ℤ) (w h : Time) (mask : Fin 2 → ℕ) : Prop :=
  ∀ f : Scalar.Symbols j.s, Twenty.outside mask f.val →
    ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
    let x := pitch j o (Caller.offset j.s f k)
    ∀ t ∈ Set.Ioc w h, switch j.h x t → ∀ q, PhysicalRead j.A x q t →
    q+j.s.low/4 ≤ t → w ≤ q → ¬ Risk (g:=g) j x q t

/-- Under the actual post-hit poll, remove the foreign-member restriction
at all protected digits. -/
def Narrow : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {a w t : Time}
    {mask : Fin 2 → ℕ} {d : Bool},
    FirstShield (g:=g) j o t mask → 2*j.s.high ≤ a → a+3*j.s.high < w →
    w ≤ t → t ≤ a+reachSpan j.s → Cradle.Splice.Voted j o a w d →
    Quiet (g:=g) j o w t mask → Shelters (g:=g) j o w t mask

def NarrowDelivered : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z v r : Time} {mask : Fin 2 → ℕ},
    FirstShield (g:=g) j o t mask →
    j.startBirth → j.startNear o t → captures j.r j.h o t → hitAt j.s j.L j.h o 0 false y z →
    z+1200*(j.s.Q:Time)*j.s.high < t →
    2*j.s.high ≤ v → t ≤ v+reachSpan j.s → v+267*j.s.high < r →
    r+40000*j.s.high = z →
    OlderRoute (g:=g) j o t ∨
    ∃ w d, w+1033*(j.s.Q:Time)*j.s.high = t ∧
      Ink (g:=g) j o v r d ∧ Ink (g:=g) j o (z+20*j.s.high) w d ∧
      (∀ k < j.s.Q, Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o k) w) ∧
      (Quiet (g:=g) j o w t mask → Letters (g:=g) j o t (inkAt j o w) mask)

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

