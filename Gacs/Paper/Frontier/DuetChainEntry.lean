module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainGoal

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

namespace Chain

/-- Exact consequence of equality in the edge count. The only
way to gain a previously missing edge with this member still
in place is its own offer to the other endpoint. -/
def OnlyGifts : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {a b u v : Time} {m : ℕ} {D : Bool},
    Panel (g:=g) j o a b → a+6600000000*j.s.high ≤ u → u ≤ v → v ≤ b →
    score (g:=g) j o a v = score (g:=g) j o a u →
    m ≤ 128 → (if D then m < 128 else 0 < m) →
    let x := siteAt (g:=g) j o m
    (∀ z ∈ Set.Icc u v, belonging j.A o x z) →
    ¬firm (g:=g) j o x D a u → firm (g:=g) j o x D a v →
    ∃ p q, u < q ∧ Taken j.A (near j.A x D) (startRim j.s a) v o p q (!D)

end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

