module

public import Gacs.Paper.Frontier.CradleBoundary
public import Gacs.Paper.Frontier.CradleRead
public import Gacs.Paper.Lift21.Scored
public import Gacs.Paper.Time19.PressureReadAfter
public import Gacs.Paper.Frontier.CorridorCover
public import Gacs.Paper.Frontier.CorridorGoal
public import Gacs.Paper.Frontier.CorridorInk
public import Gacs.Paper.Time19.PressureRipeGoal
public import Gacs.Paper.Time19.PressureTrioErase
public import Gacs.Paper.Time19.PressureTrioFirstReceiver
public import Gacs.Paper.Time19.PressureTrioIssued
public import Gacs.Paper.Time19.PressureTrioVacancy
public import Gacs.Paper.Time19.PressureTrioWake
public import Gacs.Paper.Time19.PressureTrioWakeGoal
public import Gacs.Paper.Time19.PressureTrioWins

@[expose] public section

-- kept: only what the growth proof uses
namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
namespace Ripe
variable {g : Goal} {e : Round g} {o c y : ℤ} {u t a b v : Time} {i : ℕ} {d : Bool}

def backed (e : Round g) (t : Time) :=
  e.stop + 1033*(e.j.s.Q:Time)*e.j.s.high ≤ t

def Fresh (e : Round g) (o : ℤ) (v : Time) :=
  Written e o v ∧ backed e v ∧ ∃ k < e.j.s.Q,
    (stateRow e.j.r e.j.h o (v-500*(e.j.s.Q:Time)*e.j.s.high) k).kind = .germ

def FreshInk : Prop :=
  Seeded → ∀ g (e : Round g) o v, Chase.near (installed g).plan e.j.n e.x o →
    Fresh e o v → captures e.j.r e.j.h o v → ∃ d, Cradle.signedAt g e.j o v d

end Ripe

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
