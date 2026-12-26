module

public import Gacs.Paper.Time19.PressureEffortBirth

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

theorem effortLater (seed : Seeded) (ok : Ordered e c b) (le : q ≤ b)
    (seen : e.j.h (body e.j c i.val) b = e.j.h (body e.j c i.val) q) :
    effort e c i q ≤ effort e c i b := by
  have eq : col e.j c i.val b = col e.j c i.val q := by
    unfold col Stage.data
    rw [seen]
  have more := Nat.mul_le_mul_left p₁ (Finset.card_le_card (ok.bigger seed le))
  unfold effort datedAge
  rw [eq]
  exact Nat.add_le_add_left more _

theorem effortSwitch (seed : Seeded) (ok : Ordered e c b) (st : stands e c i b)
    (sw : switch e.j.h (body e.j c i.val) b) :
    ∃ l q, l ≤ q ∧ q < b ∧ ⌊q⌋₊ < ⌊b⌋₊ ∧ b ≤ l+e.j.s.high ∧
      switch e.j.h (body e.j c i.val) l ∧
      e.j.h (body e.j c i.val) q = e.j.h (body e.j c i.val) l ∧
      (col e.j c i.val q).kind ≠ .vac ∧ Follows (atCol e.j c i.val q) (col e.j c i.val b) ∧
      Step e (body e.j c i.val) q b ∧
      ∀ t ∈ Set.Icc l q, e.j.h (body e.j c i.val) t = e.j.h (body e.j c i.val) q := by
  let j := e.j
  let y := body e.j c i.val
  have space := (ok.clear i b le_rfl st).1
  have checked := dayGuard e.waiting.1 space.inside ((ok.cap.trans e.time).trans le_self_add)
  have old : ¬Control.firstRead (j.data y b) := fun h => Kind.noConfusion (h.1.symm.trans st.on)
  have on : j.present y b := ((installed g).present _ _).mpr
    (st.on.trans_ne (by decide : Kind.germ ≠ .vac))
  obtain ⟨l,lstamp,next,present,_,_⟩ := Stage.trace_old (seed g e.j) checked sw on old
  obtain ⟨q,after,lag,upper,seen,act⟩ := Fourteen.observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite lstamp next present checked
  have lower : q+j.s.low/4 ≤ b := lag
  have qb : q < b := (lt_add_of_pos_right _ (by have := (limits j.s).2.2.1;positivity :
    (0:Time) < j.s.low/4)).trans_le lower
  obtain ⟨w,nxt,price⟩ := nextAt (j:=j) present (dayGuard e.waiting.1 space.inside
    (((next.1.le.trans ok.cap).trans e.time).trans le_self_add))
  refine ⟨l,q,after.le,qb,?_,(next.2.2 w nxt.1 nxt.2.1).trans price,lstamp,seen,?_,
    j.physical _ _ _ act,⟨b,qb,le_rfl,upper,fun t ut tv => ?_,fun t vt tv => by rw [le_antisymm tv vt]⟩,fun t ht => ?_⟩
  · obtain ⟨m,date⟩ := switches_integer (Nineteen.grid (installed g).qread j.w j.n) sw
    rw [date] at qb ⊢
    exact lt_of_lt_of_le ((Nat.floor_lt zero_le).mpr qb) (Nat.le_floor le_rfl)
  · apply ((installed g).present _ _).mp
    change j.M.L.present (j.h y q)
    change j.h y q = j.h y l at seen
    rw [seen]
    exact present
  · by_contra h
    obtain ⟨w,lo,hi,s⟩ := Thirteen.change_between j.ground.regular.right ut h
    exact (hi.trans_lt tv).not_ge (next.2.2 w (after.trans lo) s)
  · by_contra h
    obtain ⟨w,lo,hi,s⟩ := Thirteen.change_between j.ground.regular.right ht.2 (Ne.symm h)
    exact (hi.trans_lt qb).not_ge (next.2.2 w (ht.1.trans_lt lo) s)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
