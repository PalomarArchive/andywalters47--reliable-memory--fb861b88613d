module

public import Gacs.Paper.Time19.PressureRecountGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {y : ℤ} {r : Bool} {q t : Time} {k : ℕ}
theorem previous (init : e.j.startBirth) (space : near (installed g).plan e.j.n e.x y)
    (cap : q ≤ e.stop) (live : (e.j.data y q).kind = .germ) :
    ∃ u, ⌊u⌋₊ < ⌊q⌋₊ ∧ u+e.j.s.low/4 ≤ q ∧ e.j.present y u ∧
      Follows (sight e.j y u) (e.j.data y q) ∧
      Step e y u q := by
  let j := e.j
  have r := j.ground.regular.right
  have f := j.ground.regular.finite
  obtain ⟨v,early,sw,eq,last⟩ := Thirteen.latest r f y q
  change j.h y q = j.h y v at eq
  have checked := dayGuard e.waiting.1 space.inside (((early.trans cap).trans e.time).trans le_self_add)
  change (j.cell (j.h y q)).2.kind = .germ at live
  rw [eq] at live
  have old : ¬Control.firstRead (j.data y v) :=
    fun h => Kind.noConfusion (h.1.symm.trans live)
  have on : j.present y v := ((installed g).present _ _).mpr
    (live.trans_ne (by decide : Kind.germ ≠ .vac))
  obtain ⟨l,stamp,next,present,_,_⟩ := Stage.trace_old init checked sw on old
  obtain ⟨u,start,lag,upper,seen,act⟩ := Fourteen.observation j.ok.2 r f stamp next present checked
  have lower : u+j.s.low/4 ≤ v := lag
  have uv : u < v := (lt_add_of_pos_right _ (by have := (limits j.s).2.2.1;positivity :
    (0:Time) < j.s.low/4)).trans_le lower
  refine ⟨u,?_,lower.trans early,?_,?_,?_⟩
  · obtain ⟨m,date⟩ := switches_integer (Nineteen.grid (installed g).qread j.w j.n) sw
    rw [date] at uv early
    exact lt_of_lt_of_le ((Nat.floor_lt zero_le).mpr uv) (Nat.le_floor early)
  · change j.M.L.present (j.h y u)
    change j.h y u = j.h y l at seen
    rw [seen];exact present
  · change Follows _ (j.cell (j.h y q)).2
    rw [eq];exact j.physical _ _ _ act
  refine ⟨v,uv,early,upper,fun t ut small => ?_,fun t late tq => ?_⟩
  · by_contra diff
    obtain ⟨a,x,z,b⟩ := Thirteen.change_between r ut diff
    exact small.not_ge ((next.2.2 a (start.trans x) b).trans z)
  by_contra diff
  obtain ⟨a,x,z,b⟩ := Thirteen.change_between r tq (Ne.symm diff)
  exact (late.trans_lt x).not_ge (last a z b)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
