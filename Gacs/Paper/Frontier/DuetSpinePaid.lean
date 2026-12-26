module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineForward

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

/-- No need for the parent of a new occupation to have stayed in place
since the child's first visit. The cost from that visit is one mark
interval per possible remaining generation of the same root. -/
def SameLine : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {D : Bool} {a b t u : Time} {i n : ℕ},
    Zone (g:=g) j o y D a b → n ≤ 75 → beginRim j.s a ≤ u → u ≤ t → t ≤ b →
    Heir j.fields (ray j.s y D) o (startRim j.s a) i u n →
    Heir j.fields (ray j.s y D) o (startRim j.s a) i t n →
    family j.fields (ray j.s y D) o (startRim j.s a) i n (u+markTime j.s (n-i)) t

def charge (s : Level) (a : Time) : ℕ → Time
  | 0 => a + 100*s.high
  | h+1 => charge s a h + (3200500*s.high + markTime s h + 3200500*s.high)

/-- A future inward member protects the joint whenever the outer member
is present, after a budget indexed only by the maximum grant depth. -/
def InwardPaid : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {D : Bool} {a b t : Time} {i n : ℕ},
    Zone (g:=g) j o y D a b → n ≤ 75 → t ≤ b →
    Heir j.fields (ray j.s y D) o (startRim j.s a) (i+1) t n →
    ∀ v ∈ Set.Icc (charge j.s a (n-i)) t, belonging j.A o (site j y D i) v →
      belonging j.A o (site j y D (i+1)) v ∧ j.contact (site j y D i) D v

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

