module

public import Gacs.Paper.Time19.PressureEchoGoal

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

theorem orderedRead (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (st : stands e c i b) :
    ∃ u, (∃ z, switch e.j.h (body e.j c i.val) z ∧ u < z ∧ z ≤ b) ∧ u < b ∧ Step e (body e.j c i.val) u b ∧ b < u+2*e.j.s.high ∧
      e.j.present (body e.j c i.val) u ∧ Follows (atCol e.j c i.val u) (col e.j c i.val b) ∧
      ∀ t ≤ b, e.j.h (body e.j c i.val) t ≠ e.j.h (body e.j c i.val) b →
      ∀ w ≤ t, switch e.j.h (body e.j c i.val) w → w < u := by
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
  have latest : ∀ t ∈ Set.Icc v b, j.h y t = j.h y b := by
    intro t ht
    by_contra diff
    obtain ⟨a,x,z,s⟩ := Thirteen.change_between r ht.2 (Ne.symm diff)
    exact (ht.1.trans_lt x).not_ge (last a z s)
  have bound : b < v+j.M.P.upper := by
    by_contra! missing
    have upNow : Fourteen.up j.M j.h y b := by
      intro t before paid
      have lo := le_of_add_le_add_right (missing.trans paid)
      rw [latest t ⟨lo,before⟩,eq]
      exact on
    have valid : Fourteen.observed j.M j.h y b :=
      fun _ before _ => dayGuard e.waiting.1 space.inside
        (before.trans ((cap.trans e.time).trans le_self_add))
    obtain ⟨w,h,hi,s⟩ := Fourteen.last_switch j.ok.2 upNow valid ((le_add_self).trans missing)
    exact (hi.trans_le (add_le_add_left (last w h s) _)).not_ge missing
  have passed : Step e y u b := by
    refine ⟨v,uv,early,upper,fun t ut lt => ?_,fun t le tb => latest t ⟨le,tb⟩⟩
    by_contra h
    obtain ⟨w,lo,hi,s⟩ := Thirteen.change_between r ut h
    exact (hi.trans_lt lt).not_ge (next.2.2 w (after.trans lo) s)
  refine ⟨u,⟨v,sw,uv,early⟩,uv.trans_le early,passed,?_,?_,?_,?_⟩
  · rw [two_mul,← add_assoc]
    exact bound.trans (add_lt_add_left upper _)
  · change j.M.L.present (j.h y u)
    change j.h y u = j.h y l at seen
    rw [seen];exact present
  · change Follows (atCol e.j c i.val u) (j.data y b)
    unfold Stage.data
    rw [eq]
    exact j.physical _ _ _ act
  intro t ht diff w h sw₁
  have tv : t < v := lt_of_not_ge (fun le => diff (latest t ⟨le,ht⟩))
  exact lt_of_not_ge fun bad =>
    (h.trans_lt tv).not_ge (next.2.2 w (after.trans_le bad) sw₁)

theorem flag.eq (same : e.j.h (body e.j c i.val) q = e.j.h (body e.j c i.val) t) :
    flag e c i q = flag e c i t := by
  unfold flag col Stage.data
  rw [same]

/-- A read before a change lies on an earlier date. -/
theorem readBefore {y : ℤ} (h : ∃ z, switch e.j.h y z ∧ u < z ∧ z ≤ b) : ⌊u⌋₊ < ⌊b⌋₊ := by
  obtain ⟨v,sw,uv,early⟩ := h
  obtain ⟨m,date⟩ := switches_integer (Nineteen.grid (installed g).qread e.j.w e.j.n) sw
  rw [date] at uv early
  exact lt_of_lt_of_le ((Nat.floor_lt zero_le).mpr uv) (Nat.le_floor early)

theorem copied (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (st : stands e c i b) (close : closer e c i k r b) (prior : earlierPair e c i k r b) :
    ∃ u < b, (∃ z, switch e.j.h (body e.j c i.val) z ∧ u < z ∧ z ≤ b) ∧ b < u+2*e.j.s.high ∧ stands e c k u ∧ flag e c i b = flag e c k u ∧
      ∀ t ≤ b, flag e c i t ≠ flag e c i b →
        ∀ w ≤ t, switch e.j.h (body e.j c i.val) w → w < u := by
  obtain ⟨u,cert,early,gap,price,present,act,ordered⟩ := orderedRead seed cap clear st
  obtain ⟨parent,eq⟩ := parentFlag seed cap clear st close prior (readBefore cert) gap
    (((installed g).present _ _).mp present) act
  exact ⟨u,early,cert,price,parent,eq,fun t h diff => ordered t h (fun same => diff (flag.eq same))⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
