module

public import Gacs.Paper.Time19.PressureShortMarch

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
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem switchView (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (st : stands e c i b) :
    ∃ u v, ⌊u⌋₊ < ⌊b⌋₊ ∧ v ≤ b ∧ lateRead e c i v u ∧
      e.j.h (body e.j c i.val) b = e.j.h (body e.j c i.val) v ∧
      (∀ t ∈ Set.Icc v b, e.j.h (body e.j c i.val) t = e.j.h (body e.j c i.val) b) ∧
      Step e (body e.j c i.val) u v ∧ stands e c i v := by
  let j := e.j
  let y := body e.j c i.val
  have r := j.ground.regular.right
  have f := j.ground.regular.finite
  obtain ⟨v,early,sw,eq,last⟩ := Thirteen.latest r f y b
  change j.h y b = j.h y v at eq
  have space := (clear i b le_rfl st).1
  have checked := dayGuard e.waiting.1 space.inside (((early.trans cap).trans e.time).trans le_self_add)
  have live := st.onAt eq.symm
  have old : ¬Control.firstRead (j.data y v) := fun h => Kind.noConfusion (h.1.symm.trans live)
  have on : j.present y v := ((installed g).present _ _).mpr
    (live.trans_ne (by decide : Kind.germ ≠ .vac))
  obtain ⟨l,stamp,next,present,_,_⟩ := Stage.trace_old (seed g e.j) checked sw on old
  obtain ⟨u,after,lag,upper,seen,act⟩ := Fourteen.observation j.ok.2 r f stamp next present checked
  have lower : u+j.s.low/4 ≤ v := lag
  have uv : u < v := (lt_add_of_pos_right _ (by have := (limits j.s).2.2.1;positivity :
    (0:Time) < j.s.low/4)).trans_le lower
  refine ⟨u,v,?_,early,⟨uv,upper,?_,j.physical _ _ _ act⟩,eq,?_⟩
  · obtain ⟨m,date⟩ := switches_integer (Nineteen.grid (installed g).qread j.w j.n) sw
    rw [date] at uv early
    exact lt_of_lt_of_le ((Nat.floor_lt zero_le).mpr uv) (Nat.le_floor early)
  · change j.M.L.present (j.h y u)
    change j.h y u = j.h y l at seen
    rw [seen];exact present
  have const : ∀ t ∈ Set.Icc v b, j.h y t = j.h y b := by
    intro t ht
    by_contra diff
    obtain ⟨a,x,z,s⟩ := Thirteen.change_between r ht.2 (Ne.symm diff)
    exact (ht.1.trans_lt x).not_ge (last a z s)
  refine ⟨const,⟨v,uv,le_rfl,upper,fun t ut tv => ?_,fun t vt tv => by rw [le_antisymm tv vt]⟩,
    st.back ⟨live,?_⟩ early fun t ht => .inr (const t ht)⟩
  · by_contra h
    obtain ⟨w,lo,hi,s⟩ := Thirteen.change_between r ut h
    exact (hi.trans_lt tv).not_ge (next.2.2 w (after.trans lo) s)
  · change (j.cell (j.h y v)).2.core.val.addr.val = i.val
    rw [←eq]; exact st.2.1

theorem datedAge.eq (same : e.j.h (body e.j c i.val) q = e.j.h (body e.j c i.val) t) :
    datedAge e c i q = datedAge e c i t := by
  unfold datedAge col Stage.data
  rw [same]

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
