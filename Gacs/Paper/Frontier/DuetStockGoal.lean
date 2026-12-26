module

public import Gacs.Paper.Frontier.DuetWebChecks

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


/-- The last terminal nonmember at the given origin, or the first
reappearance date if none remain. The one tick slack pays grid alignment. -/
structure LastStock (j : MachineStage g) (o : ℤ) (b t q : Time) (n : ℕ) : Prop where
  site : n < j.s.Q
  after : b ≤ q
  before : q ≤ b+oldLag j.s j.s.Q
  mark : q = b ∨ Twelve.colony (pitch j o n) (atCell j.A ⟨pitch j o n,q⟩).toHead = o ∧
    Mature (atCell j.A ⟨pitch j o n,q⟩) (15000000*j.s.Q)
  stop : Spent (g:=g) j o (q+1) t

def DateStock : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {b t : Time},
    Dry (g:=g) j o t → cohort j.r j.h o t → LastOwner (g:=g) j o x b t →
    4*j.s.high < b → ∃ q n, LastStock (g:=g) j o b t q n

/-- Within the short reconnection window, the marked pitch must
be young whenever it is a member of this colony. -/
def LowAtStock : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {a w b t q v : Time} {n : ℕ} {d : Bool},
    j.startBirth → Dry (g:=g) j o t → AfterGap (g:=g) j o x b →
    2*j.s.high ≤ a → a+267*j.s.high < w → w+1033*(j.s.Q:Time)*j.s.high = b →
    Cradle.Splice.Voted j o a w d → LastStock (g:=g) j o b t q n →
    q ≤ v → v ≤ q+9000000000*j.s.high → v ≤ t →
      belonging j.A o (pitch j o n) v → 4*posAge j (pitch j o n) v + 48 ≤ j.s.Q


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

