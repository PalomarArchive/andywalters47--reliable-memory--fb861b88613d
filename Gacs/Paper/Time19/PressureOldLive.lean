module

public import Gacs.Paper.Time19.PressureZero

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

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x c y : ℤ} {a b t u v q : Time}
  {r : Bool} {i : Address j.s}
/-- The previous call of a cell which is not a fresh birth. It may be dormant. -/
theorem priorOld (start : j.startBirth) (loc : LocalInput j.trial p.orbit j.n x j.w)
    (space : anchored j x c) (byThen : t ≤ byFinish p.plan j.n + 3*j.s.high)
    (here : (col j c i.val t).kind ≠ .vac) (aged : ¬Control.firstRead (col j c i.val t)) :
    ∃ q, ⌊q⌋₊ < ⌊t⌋₊ ∧ q+j.s.low/4 ≤ t ∧
      j.present (body j c i.val) q ∧ Follows (atCol j c i.val q) (col j c i.val t) := by
  let z := body j c i.val
  obtain ⟨v,early,sw,eq,_⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite z t
  change j.h z t = j.h z v at eq
  change (j.cell (j.h z t)).2.kind ≠ .vac at here
  change ¬Control.firstRead (j.cell (j.h z t)).2 at aged
  rw [eq] at here aged
  have checked := dayGuard loc (space i) (early.trans byThen)
  have old : ¬ Control.firstRead (j.data z v) := aged
  have on : j.present z v := (p.present _ _).mpr here
  obtain ⟨r,stamp,next,present,_,_⟩ := Stage.trace_old start checked sw on old
  obtain ⟨q,_,lag,_,seen,act⟩ := observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite stamp next present checked
  have lower : q + j.s.low/4 ≤ v := lag
  have qv : q < v := (lt_add_of_pos_right _ (by have := (limits j.s).2.2.1;positivity :
    (0:Time) < j.s.low/4)).trans_le lower
  refine ⟨q,?_,lower.trans early,?_,?_⟩
  · obtain ⟨m,date⟩ := switches_integer (Nineteen.grid p.qread j.w j.n) sw
    rw [date] at qv early
    exact lt_of_lt_of_le ((Nat.floor_lt (by exact zero_le)).mpr qv) (Nat.le_floor early)
  · change j.M.L.present (j.h z q)
    change j.h z q = j.h z r at seen
    rw [seen];exact present
  change Follows _ (j.cell (j.h z t)).2
  rw [eq]
  exact j.physical _ _ _ act

theorem priorLive (start : j.startBirth) (loc : LocalInput j.trial p.orbit j.n x j.w)
    (space : anchored j x c) (byThen : t ≤ byFinish p.plan j.n + 3*j.s.high)
    (live : (col j c i.val t).kind.live) :
    ∃ q, ⌊q⌋₊ < ⌊t⌋₊ ∧ q+j.s.low/4 ≤ t ∧
      j.present (body j c i.val) q ∧ Follows (atCol j c i.val q) (col j c i.val t) :=
  priorOld start loc space byThen live.1 fun h => live.2 h.1

theorem sameRootSide (see : (atCol j c i.val q).adjacent r = true)
    (pos : ((atCol j c i.val q).side r).2.core.val.addr.val = i.val + sign r) :
    col j c ((atCol j c i.val q).side r).2.core.val.addr.val q =
      ((atCol j c i.val q).side r).2 := by
  obtain ⟨-,same⟩ := Stage.nearby (j:=j) (x:=body j c i.val) (t:=q) see
  change ((atCol j c i.val q).side r).2 = j.data (donor j (body j c i.val) r) q at same
  rw [donorBody] at same
  rw [col,pos]
  exact same.symm
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
