module

public import Gacs.Paper.Frontier.CradleBoundary
public import Gacs.Paper.Time19.PressureReadAfter
public import Gacs.Paper.Frontier.CorridorCover
public import Gacs.Paper.Frontier.CorridorGoal
public import Gacs.Paper.Frontier.CorridorInk
public import Gacs.Paper.Time19.PressureTrioFirstReceiver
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
namespace Trio
variable {g : Goal} {e : Round g} {c z : ℤ}
variable {a b q u t : Time} {i w : Address e.j.s} {k n : ℕ}
variable {h m : ℕ} {v : ℕ → ℕ}
variable {d : Duel (installed g).plan e.j.n e.x} {U : Option Bool → ℕ}
variable {x y : ℤ} {r bit : Bool}

theorem afterStamp (space : near (installed g).plan e.j.n e.x y)
    (paid : a+e.j.s.high ≤ e.stop) (sw : switch e.j.h y a) (on : e.j.present y a) :
    ∃ q b, a < q ∧ q < b ∧ b ≤ a+e.j.s.high ∧ Seven.nextSwitch e.j.h y a b ∧
      e.j.data y q = e.j.data y a ∧ Follows (sight e.j y q) (e.j.data y b) := by
  have today := dayGuard e.waiting.1 space.inside (((le_self_add.trans paid).trans e.time).trans le_self_add)
  obtain ⟨b,next,up⟩ := nextAt (j:=e.j) on today
  have clear := dayGuard e.waiting.1 space.inside (((up.trans paid).trans e.time).trans le_self_add)
  obtain ⟨q,lt,room,_,eq,act⟩ := Fourteen.observation e.j.ok.2 e.j.ground.regular.right
    e.j.ground.regular.finite sw next on clear
  have qb : q < b := (lt_add_of_pos_right _ (by
    have := e.j.M.P.pos
    positivity : 0 < e.j.M.P.lower/4)).trans_le room
  refine ⟨q,b,lt,qb,up,next,?_,e.j.physical _ _ _ act⟩
  change e.j.h y q = e.j.h y a at eq
  unfold Stage.data
  rw [eq]

end Trio

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
