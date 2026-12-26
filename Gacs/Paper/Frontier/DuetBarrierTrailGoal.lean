module

public import Gacs.Paper.Frontier.DuetBarrierStep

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
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

namespace Barrier
variable {n m : ℕ} {l r : Time}

variable {ρ : Time → ℕ}

/-- An adjacent vacancy history in the central band. At a jump
from one pitch to the next we retain the old pitch at the common
date. Intermediate-value here is only for integer positions. -/
structure Trail (j : MachineStage g) (dye : Bool) (X : ℤ) (p q : Time) (ρ : Time → ℕ) : Prop where
  order : p ≤ q
  ends : (ρ p = 1 ∨ ρ p = 87) ∧ ρ q = 44
  range : ∀ u ∈ Set.Icc p q, 1 ≤ ρ u ∧ ρ u ≤ 87
  blocked : ∀ u ∈ Set.Icc p q, Blocked (g:=g) j dye ((ray j.s X true).place (ρ u)) u
  cross : ∀ l r, p ≤ l → l ≤ r → r ≤ q → ∀ k,
    (ρ l ≤ k ∧ k ≤ ρ r ∨ ρ r ≤ k ∧ k ≤ ρ l) →
      ∃ u ∈ Set.Icc l r, ρ u = k

def Stop : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {i : ℕ} {a w t p q : Time} {ρ : Time → ℕ} {dye : Bool},
    Patch (g:=g) j o (pitch j o i) a w t → Dyed (g:=g) j dye (pitch j o i) a w →
    700 < i → (i:ℤ)+700 < center j.s → cohort j.r j.h o t →
    w < p → q ≤ t → ¬Trail (g:=g) j dye (pitch j o (i-44)) p q ρ

/-- From the last vacant letter at a digit, follow the real
nonadjacent read to a vacant adjacent pitch until leaving the band. -/
def Retreat : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {i : ℕ} {a w t q : Time} {dye : Bool},
    Patch (g:=g) j o (pitch j o i) a w t → Dyed (g:=g) j dye (pitch j o i) a w → 700 < i →
    q ∈ Set.Icc w t → (j.data (pitch j o i) q).kind = .vac →
    ∃ p ρ, w < p ∧ Trail (g:=g) j dye (pitch j o (i-44)) p q ρ

def NoErasure : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {a w t : Time}
    {mask : Fin 2 → ℕ} {d : Bool},
    FirstShield (g:=g) j o t mask → 2*j.s.high ≤ a → a+8*j.s.high < w →
    w ≤ t → t ≤ a+reachSpan j.s → Cradle.Splice.Voted j o a w d →
    cohort j.r j.h o t → NoLoss (g:=g) j o w t mask

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

