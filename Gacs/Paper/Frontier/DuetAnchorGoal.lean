module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetPassageAlong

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

namespace Passage
open Seventeen.Locus

/-- A single interval for each possible inward grant, including
the terminal uninterrupted life. -/
def earned (s : Level) (a : Time) : ℕ → Time
  | 0 => beginRim s a
  | n+1 => earned s a n + 3200500*s.high

def AnchorStep : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {a t b : Time} {n : ℕ} {D : Bool},
    Window (g:=g) j o a t → b ≤ a+11000000000*j.s.high →
    aimed j.s o x D (n+21) →
    belonging j.A o (near j.A x D) b →
    Gap15.loadAt j.fields ⟨near j.A x D,b⟩ ≤ n →
    stands (g:=g) j o x D (earned j.s a (n+1)) b

/-- The old sector argument need not reach the middle. Already
from radius 64 there is never a gap, on both sides simultaneously. -/
def SixtyFour : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {a t v : Time} {D : Bool},
    Window (g:=g) j o a t → a+6600000000*j.s.high ≤ v →
    v+500000000*j.s.high ≤ a+9500000000*j.s.high →
    aimed j.s o x D 64 → belonging j.A o x v ∧ joining (g:=g) j o x D v

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

