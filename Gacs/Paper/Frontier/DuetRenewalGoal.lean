module

public import Gacs.Paper.Frontier.DuetLongGuard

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
/-- A valid survivor of the first reader mask, carrying the
last home ballot and the earlier and later dates of that ballot. -/
structure Edition (j : MachineStage g) (o : ℤ) (i : ℕ) (a w t : Time) : Prop where
  left : 700 < i
  right : (i:ℤ)+900 < center j.s
  row : cohort j.r j.h o t
  stretch : Aisle (g:=g) j o (pitch j o i) a w t
  low : w ≤ a+500*(j.s.Q:Time)*j.s.high
  threshold : ∀ x, Near j.s (pitch j o i) x 700 → ∀ q, a+3000*(j.s.Q:Time)*j.s.high ≤ q → q ≤ t →
    Twelve.colony x (atCell j.A ⟨x,q⟩).toHead = o →
    ¬Mature (atCell j.A ⟨x,q⟩) (15000000*j.s.Q)
  poll : ∀ k < j.s.Q, Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o k) w

def Renewal : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {i : ℕ} {a w t q : Time},
    Edition (g:=g) j o i a w t → Near j.s (pitch j o i) x 530 →
    a+reachSpan j.s < q → q ≤ t →
    ∃ u, w < u ∧ u+2*j.s.high ≤ q ∧ q ≤ u+5000000000*j.s.high ∧ belonging j.A o x u

def LongForeign : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {i : ℕ} {a w t q : Time},
    Edition (g:=g) j o i a w t → q ∈ Set.Icc w t →
    (j.data (pitch j o i) q).kind = .member → belonging j.A o (pitch j o i) q

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

