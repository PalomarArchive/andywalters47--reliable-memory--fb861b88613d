module

public import Exit21.Paid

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

/-- Radial coordinates run from an outer pitch towards the centre. -/
abbrev site (j : MachineStage g) (y : ℤ) (D : Bool) (i : ℕ) := (ray j.s y D).place i

structure Zone (j : MachineStage g) (o y : ℤ) (D : Bool) (a b : Time) : Prop where
  tests : RimTests j.A o y D a b
  safe : ∀ i ≤ 120, FrontTests j.A (site j y D i) a b
  young : ∀ i ≤ 120, ∀ t ∈ Set.Icc a b, belonging j.A o (site j y D i) t →
    j.PaidExit (site j y D i) t

def wait (s : Level) (a : Time) (m : ℕ) :=
  a+100*s.high+(m:Time)*(3200500*s.high)

/-- Only the next inward member has to have a future relative,
not the whole intervening row. From the charged date on, every
surviving outward member must have its inward link. -/
def Inward : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {D : Bool} {a b t : Time} {i n : ℕ},
    Zone (g:=g) j o y D a b → n ≤ 75 → t ≤ b →
    Heir j.fields (ray j.s y D) o (startRim j.s a) (i+1) t n →
    ∀ v ∈ Set.Icc (wait j.s a n) t, belonging j.A o (site j y D i) v →
      belonging j.A o (site j y D (i+1)) v ∧ j.contact (site j y D i) D v

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

