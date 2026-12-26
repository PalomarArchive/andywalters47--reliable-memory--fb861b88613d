module

public import Gacs.Paper.Frontier.DuetImpactAlong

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

/-- Spend the guaranteed packet width at the two allowed error
positions. Nothing is changed in the reader or code. -/
def Wide (j : MachineStage g) (o : ℤ) (t : Time) (mask : Fin 2 → ℕ) :=
  FirstShield (g:=g) j o t mask ∧
    ∀ f : Scalar.Symbols j.s, Twenty.outside mask f.val →
      ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
      let i := Caller.offset j.s f k
      Stage.inside j.s i 1000000000000000 ∧
        j.cleanStrip o i 1000000000000000 0 t

/-- Only the remote late-hit readings still need a persistence
argument. The reader is free to choose the actual pair of excluded
symbol intervals provided by the single early observation. -/
def Remote : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z q a w : Time}
    {d : Bool} {i n : ℕ} {mask : Fin 2 → ℕ},
    Wide (g:=g) j o t mask → j.startBirth → Stage.evaluated Assembly.receiver g j →
    j.startCapture o t → Entry j o t → hitAt j.s j.L j.h o 0 false y z →
    Peak (g:=g) j o t q i n → Poll (g:=g) j o z q a w d →
    Letters (g:=g) j o w (inkAt j o w) mask →
    w+600*(j.s.Q:Time)*j.s.high ≤ z →
    ∀ f : Scalar.Symbols j.s, Twenty.outside mask f.val →
    ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
    let x := pitch j o (Caller.offset j.s f k)
    ∀ v ∈ Set.Ioc w t, switch j.h x v →
    ∀ p, w ≤ p → PhysicalRead j.A x p v → p+j.s.low/4 ≤ v →
    (z+100000000000000*j.s.high < p ∨ w+(j.s.compute:Time)*j.s.low ≤ p) →
    belonging j.A o x p → posAge j x p < j.s.compute



def Distant : Prop := Remote → Cradle.Glass.EarlyRest
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

