module

public import Gacs.Paper.Frontier.DuetImpactRetain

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


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

/-- A strike entirely before the witnessed print leaves the
whole later colony observable, including both end pitches. -/
def HitBefore : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z q a w : Time}
    {d : Bool} {i n : ℕ} {mask : Fin 2 → ℕ},
    FirstShield (g:=g) j o t mask → j.startBirth → Stage.evaluated Assembly.receiver g j →
    j.startCapture o t → Entry j o t → hitAt j.s j.L j.h o 0 false y z →
    Peak (g:=g) j o t q i n → Poll (g:=g) j o z q a w d →
    Letters (g:=g) j o w (inkAt j o w) mask →
    z+600*(j.s.Q:Time)*j.s.high ≤ w →
    ∀ f : Scalar.Symbols j.s, Twenty.outside mask f.val →
    ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
    let x := pitch j o (Caller.offset j.s f k)
    ∀ v ∈ Set.Ioc w t, switch j.h x v →
    ∀ p, w ≤ p → PhysicalRead j.A x p v → p+j.s.low/4 ≤ v →
    belonging j.A o x p → posAge j x p < j.s.compute


/-- Print first, then the strike. This requires isolating a
possibly fabricated member age at the strike. -/
def HitAfter : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z q a w : Time}
    {d : Bool} {i n : ℕ} {mask : Fin 2 → ℕ},
    FirstShield (g:=g) j o t mask → j.startBirth → Stage.evaluated Assembly.receiver g j →
    j.startCapture o t → Entry j o t → hitAt j.s j.L j.h o 0 false y z →
    Peak (g:=g) j o t q i n → Poll (g:=g) j o z q a w d →
    Letters (g:=g) j o w (inkAt j o w) mask →
    w+600*(j.s.Q:Time)*j.s.high ≤ z →
    ∀ f : Scalar.Symbols j.s, Twenty.outside mask f.val →
    ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
    let x := pitch j o (Caller.offset j.s f k)
    ∀ v ∈ Set.Ioc w t, switch j.h x v →
    ∀ p, w ≤ p → PhysicalRead j.A x p v → p+j.s.low/4 ≤ v →
    belonging j.A o x p → posAge j x p < j.s.compute


/-- An earlier settlement, if there is enough time for
an overwrite, would already force a first capture. -/
def PostEarly : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z q a w : Time}
    {d : Bool} {i n : ℕ},
    j.startBirth → j.startNear o t → captures j.r j.h o t →
    hitAt j.s j.L j.h o 0 false y z →
    Peak (g:=g) j o t q i n → Poll (g:=g) j o z q a w d →
    z+600*(j.s.Q:Time)*j.s.high ≤ w →
    w+(j.s.compute:Time)*j.s.low ≤ t →
    ∃ v, w ≤ v ∧ v < w+(j.s.compute:Time)*j.s.low ∧
      candidate j.r j.h o v ∧ patient j.r j.h o v
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

