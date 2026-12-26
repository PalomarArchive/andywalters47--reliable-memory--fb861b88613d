module

public import Gacs.Paper.Frontier.DuetWings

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
/-- The real two sites, no clock or packet assumptions on a third. -/
def joining (j : MachineStage g) (o x : ℤ) (D : Bool) (u : Time) :=
  belonging j.A o (near j.A x D) u ∧ j.contact x D u

/-- A genuine first meeting cannot arise after the inner member's
last fatal read. The member on the outer side cannot use an armed
neighbour to perform the synchronizing write. -/
def LastRead : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {x : ℤ} {D : Bool} {a u c : Time},
    MemberRun j.A x a c → MemberRun j.A (near j.A x D) a c →
    a+50*j.s.high ≤ u → u < c → c ≤ u+j.s.high →
    j.dieLeft (near j.A x D) u = 1 →
    (∀ z ∈ Set.Icc u c, j.h (near j.A x D) z = j.h (near j.A x D) u) →
    j.contact x D c → j.contact x D u

/-- One inward step of the support argument. Only a site outside
the two-direction band can be used as the outer site. -/
def Along : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {a t u v : Time} {i : ℕ} {D : Bool},
    Window (g:=g) j o a t → i < j.s.Q →
    (if D then (i:ℤ)+22 ≤ Twelve.center j.s else Twelve.center j.s+22 ≤ (i:ℤ)) →
    a+4*j.s.high ≤ u → u+3200500*j.s.high ≤ v → v ≤ a+9500000000*j.s.high →
    let x := pitch j o i
    (∀ z ∈ Set.Icc u v, belonging j.A o (near j.A x D) z →
      joining (g:=g) j o (near j.A x D) D z) →
    belonging j.A o x v → joining (g:=g) j o x D v
end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

