module

public import Gacs.Paper.Frontier.DuetFirstCover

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

/-- Keep the actual paid route on the older alternative. A lone
membership witness may be unrelated to the observed candidate. -/
def OlderRoute (j : MachineStage g) (o : ℤ) (t : Time) : Prop :=
  ∃ i < j.s.Q, ∃ a b x, a ≤ b ∧ b+300*(j.s.Q:Time)*j.s.high ≤ t ∧
    belonging j.A o x b ∧ ∃ z : Event, z.x = x ∧ b ≤ z.t ∧
      belonging j.A o x z.t ∧
      (∀ q ∈ Set.Icc b z.t, (j.data x q).kind.live) ∧
      ∃ n, 25*n ≤ j.s.Q ∧ Seventeen.Locus.Path j.A a o z ⟨pitch j o i,t⟩ n

/-- A change from one real source to two inspection times. If there
was no ancestor already in office at u, the same underlying address
was still a mature nonmember at p, up to 800Q high dwells earlier. -/
def RealFork : Prop :=
  ∀ {g : Goal} (r : MachineStage g) {o : ℤ} {a p u b : Time} {i : ℕ},
    funded r.s → i < r.s.Q → cohort r.r r.h o b →
    (∀ y, 25*|y-pitch r o i| ≤ (r.s.next.B:ℤ) →
      Seventeen.Locus.Column r.A y a b ∧ ∀ t ∈ Set.Icc a b, viewed r.A y t) →
    b ≤ a+reachSpan r.s → a+r.s.high < p → p ≤ u →
    u+500*(r.s.Q:Time)*r.s.high = b → u ≤ p+800*(r.s.Q:Time)*r.s.high →
    OlderRoute (g:=g) r o b ∨ ∃ x,
      Twelve.colony x (atCell r.A ⟨x,p⟩).toHead = o ∧
        Mature (atCell r.A ⟨x,p⟩) (768*r.s.Q)

/-- The real observation interval needed by the backward trace. Unlike
deepPast it need not start before a fault which has already ended. -/
structure PaidRow (j : MachineStage g) (o : ℤ) (a b : Time) : Prop where
  ready : 2*j.s.high ≤ a
  span : b ≤ a+reachSpan j.s
  check : ∀ k < j.s.Q, ∀ y, 25*|y-pitch j o k| ≤ (j.s.next.B:ℤ) →
    Seventeen.Locus.Column j.A y a b ∧ ∀ t ∈ Set.Icc a b, viewed j.A y t

def PaidBirth : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z a : Time},
    j.startNear o t → hitAt j.s j.L j.h o 0 false y z →
    z+20*j.s.high ≤ a → t ≤ a+reachSpan j.s → PaidRow (g:=g) j o a t

/-- For a first capture with an earlier hit, classify the actual
terminal source. An older member is explicitly separate. Otherwise
the whole late sheet has a common dye and is already past the ballot.
No assumption on the state at or before the hit. -/
def PostStrike : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z : Time},
    j.startNear o t → captures j.r j.h o t → hitAt j.s j.L j.h o 0 false y z →
    z+1200*(j.s.Q:Time)*j.s.high < t →
    OlderRoute (g:=g) j o t ∨
    ∃ a w d, z+20*j.s.high ≤ a ∧ a+267*j.s.high < w ∧
      w+1033*(j.s.Q:Time)*j.s.high = t ∧ Cradle.Splice.Voted j o a w d

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

