module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpine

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


namespace Spine

variable {y : ℤ}

/-- The post-stock interval starts at q+1. An endpoint may enter,
die and return. Only an occupation after the earned depth deadline
is used. -/
structure Window (j : MachineStage g) (o : ℤ) (a t : Time) : Prop where
  dry : Coverage (g:=g) j o a t
  row : cohort j.r j.h o t
  floor : 4*j.s.high ≤ a
  spent : Spent (g:=g) j o a t
  room : a+14000000000*j.s.high ≤ t
  young : ∀ v ∈ Set.Icc a (a+14000000000*j.s.high),
    ∀ x, belonging j.A o x v → j.PaidExit x v

def edge (s : Level) (D : Bool) (m : ℕ) := if D then m else s.Q-1-m

def Wing (j : MachineStage g) (o : ℤ) (v : Time) :=
  ∀ D m, sector j.s o (pitch j o (edge j.s D m)) D → m < j.s.Q →
    belonging j.A o (pitch j o (edge j.s D m)) v

def BothWings : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {a t v : Time},
    Window (g:=g) j o a t →
    a+6600000000*j.s.high ≤ v → v ≤ a+9500000000*j.s.high →
    Wing (g:=g) j o v

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

