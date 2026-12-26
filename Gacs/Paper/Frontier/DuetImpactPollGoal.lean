module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactConversion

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

/-- A common old colour and a warm interval of 400Q dwells
on one side of the strike. The latest mature input on any
protected bit follows within 2000Q dwells. -/
structure Poll (j : MachineStage g) (o : ℤ) (z q a w : Time) (d : Bool) : Prop where
  floor : 2*j.s.high ≤ a
  warm : a+400*(j.s.Q:Time)*j.s.high = w
  paid : w+500*(j.s.Q:Time)*j.s.high ≤ q
  recent : q ≤ w+2000*(j.s.Q:Time)*j.s.high
  gap : w+600*(j.s.Q:Time)*j.s.high ≤ z ∨ z+600*(j.s.Q:Time)*j.s.high ≤ w
  vote : Cradle.Splice.Voted j o a w d

def Ballot : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z q : Time} {i n : ℕ},
    j.startBirth → j.startNear o t → captures j.r j.h o t →
    hitAt j.s j.L j.h o 0 false y z → Peak (g:=g) j o t q i n →
    ∃ a w d, Poll (g:=g) j o z q a w d

/-- The registers at the poll date, with the same protected
indices as at the ultimate capture. -/
def Printed : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z q a w : Time}
    {d : Bool} {mask : Fin 2 → ℕ},
    FirstShield (g:=g) j o t mask → j.startBirth → j.startNear o t →
    hitAt j.s j.L j.h o 0 false y z → q ≤ t →
    Poll (g:=g) j o z q a w d → Letters (g:=g) j o w (inkAt j o w) mask

def Protected : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z q a w : Time}
    {d : Bool} {i n : ℕ} {mask : Fin 2 → ℕ},
    FirstShield (g:=g) j o t mask → j.startBirth → Stage.evaluated Assembly.receiver g j →
    j.startCapture o t → Entry j o t → hitAt j.s j.L j.h o 0 false y z →
    Peak (g:=g) j o t q i n → Poll (g:=g) j o z q a w d →
    Letters (g:=g) j o w (inkAt j o w) mask → Letters (g:=g) j o t (inkAt j o w) mask
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

