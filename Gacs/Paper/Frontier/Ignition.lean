module

public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.FloorSeen
public import Gacs.Paper.Frontier.EarlyBank
public import Gacs.Paper.Lift21.Route

/-! §§19–21. Connect the first actual occupied observation to the
same Cycle.Entry used for all subsequent periods. A supported lower
row is a necessary physical witness, never the probability of arrival. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ignition
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

/-- First physical entry at this origin, on the very same history. -/
def first (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (z : ℤ) (u : Time) :=
  WorkBand.Cycle.Entry j z u ∧ ∀ r, r < u → ¬ WorkBand.Cycle.Entry j z r

/-- §§19.5, 21.3 → initialTape. Prove fresh control fields only
on actual initial captures satisfying the existing entry predicate.
The start, early birth below, observation and successful execution
below are available at this point in the induction. -/
abbrev boot : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val),
    j.startBirth → WorkBand.Cycle.MailTime.seen g j →
    Stage.evaluated Assembly.receiver g j →
    ∀ x t, j.startCapture x t → WorkBand.Cycle.Entry j x t →
      Control.firstRead ((Assembly.receiver.design g).cell (j.n+1) (content j.r.tracks (block j.s j.L j.h x t))).2

/-- The activation field in the induction from below. -/
abbrev tape : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val),
    j.startBirth → WorkBand.Cycle.MailTime.seen g j →
      Stage.evaluated Assembly.receiver g j → j.activated

abbrev Choice :=
  ∀ g, Trial (Assembly.receiver.design g).base g.val → ∀ n, ℤ → Strategy (Assembly.receiver.design g) n

/-- §21.11 → growth. The exact step for each tagged visit. A
shortfall has to be paid by one of this attempt's own requests.
The same choice must also satisfy initial, real and the six time,
causality and separation fields of Frontier. -/
abbrev growth (strategy : Choice) : Prop :=
  ∀ g (m : Trial (Assembly.receiver.design g).base g.val) (n : ℕ) (x : ℤ),
    let p := Assembly.receiver.design g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, ∀ (i : Fin (Lift21.rounds p.plan n)) z,
      y.tag w i.val z → z.date + Lift21.attempt p.orbit n (p.germ n) w z ≤ Lift21.byFinish p.plan n →
        ∃ z', y.tag w (i.val+1) z' ∧ z.date ≤ z'.date ∧
          z'.date ≤ z.date + Lift21.attempt p.orbit n (p.germ n) w z ∧
          Lift21.lengthAt p.orbit n (p.germ n) w z ≤ Lift21.lengthAt p.orbit n (p.germ n) w z' ∧
            (5 * Lift21.lengthAt p.orbit n (p.germ n) w z ≤ 4 * Lift21.lengthAt p.orbit n (p.germ n) w z' ∨
              ∃ j r, y.ask w (i,j) = some r ∧ Lift21.reading n m p.orbit w r)

/-- What the first-colony test must deliver. On each local history
from the homogeneous start, either a genuine first entry within
the spatial and time bound or the complete paid shortfall series
of §21.11. A choice of schedule and a physical pursuit remain open.
This never asks for success on every coin sequence. -/
def FirstBody : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (x : ℤ),
    let p := Assembly.receiver.design g
    ∀ y : Lift21.Plan j.trial p.orbit j.n x,
    Nonempty (Lift21.Pursuit j.trial p.orbit j.n x (p.germ j.n)
      (Lift21.pending j.trial p.orbit j.n x) y) →
    Lift21.LocalInput j.trial p.orbit j.n x j.w →
      (∃ z u, x-78*Lift21.big p.plan j.n < z ∧ z < x+79*Lift21.big p.plan j.n ∧
        u ≤ Lift21.byFinish p.plan j.n ∧ first g j z u) ∨
      Lift21.series j.trial p.orbit j.n y.draws j.w

end
end Gacs.Paper.Frontier.Ignition
