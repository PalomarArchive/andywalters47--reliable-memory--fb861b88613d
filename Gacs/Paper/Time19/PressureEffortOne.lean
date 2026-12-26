module

public import Gacs.Paper.Time19.PressureVolume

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

theorem payMarch {s : Level} {d : D s} {v : Input (Control.S s)}
    (old : v.center.2.kind = .germ) (live : d.kind = .germ)
    (step : Follows v d) (positive : 0 < v.center.2.marchWait.val)
    (young : v.center.2.core.val.age.val < s.U-2)
    (paid : v.center.2.marchWait.val ≤ Seventeen.pause → mayMarch (cells v)) :
    p₁ * v.center.2.core.val.age.val + (p₁-v.center.2.marchWait.val) + 1 ≤
      p₁ * d.core.val.age.val + (p₁-d.marchWait.val) := by
  obtain ⟨age,count⟩ := marchData step old live
  have release : ¬(0 < v.center.2.marchWait.val ∧ v.center.2.marchWait.val ≤ Seventeen.pause ∧
      ¬mayMarch (cells v)) := fun h => h.2.2 (paid h.2.1)
  rw [marchRegular (i:=v) old (.inl young),Seventeen.resumed,ite_eq_right release] at count
  by_cases act : v.center.2.marchWait.val = 1
  · have go := paid (by rw [act];decide)
    have due := (fires _).mpr act
    have mark : d.core.val.age.val = v.center.2.core.val.age.val + 1 := by
      rw [age,march,ite_eq_left ⟨due,go⟩]
      exact (plus_age (x:=(cells v).center) go.2.1).1
    rw [mark,act]
    simp only [show p₁ = 132 by rfl]
    omega
  have wait : d.marchWait.val = v.center.2.marchWait.val - 1 := by
    rw [count]
    change (waitStep true _).2.val = _
    simp [waitStep,positive.ne',act]
  have forward := advances (i:=v) old
  rw [←(readout step old live).2.1] at forward
  have bound := v.center.2.marchWait.isLt
  have first := Nat.mul_le_mul_left p₁ forward
  omega

theorem effortOne (seed : Seeded) (ok : Ordered e c b) (st : stands e c i b)
    (prev : stands e c i q) (before : q ≤ b)
    (act : Follows (atCol e.j c i.val q) (col e.j c i.val b))
    (paid : (col e.j c i.val q).marchWait.val ≤ Seventeen.pause →
      mayMarch (cells (atCol e.j c i.val q))) :
    effort e c i q + 1 ≤ effort e c i b := by
  have first := payMarch prev.on st.on act (prev.reset seed (ok.before before)).1
    (earlyClock seed (ok.clear i q before prev).1 (before.trans ok.cap) prev.on) paid
  change p₁ * datedAge e c i q + (p₁-(col e.j c i.val q).marchWait.val) + 1 ≤
      p₁ * datedAge e c i b + (p₁-(col e.j c i.val b).marchWait.val) at first
  have more := Nat.mul_le_mul_left p₁ (Finset.card_le_card (ok.bigger seed before))
  unfold effort
  omega

theorem effortFail (seed : Seeded) (ok : Ordered e c b) (st : stands e c i b)
    (prev : stands e c i q) (before : q ≤ b)
    (act : Follows (atCol e.j c i.val q) (col e.j c i.val b))
    (low : (col e.j c i.val q).marchWait.val ≤ Seventeen.pause)
    (failed : ¬mayMarch (cells (atCol e.j c i.val q))) :
    ∃ k, stands e c k q ∧ effort e c k q + 2 ≤ effort e c i b := by
  obtain ⟨j,side,lag⟩ := genuineJam seed g e c q (ok.before before) i prev low failed
  have pos := (prev.reset seed (ok.before before)).1
  have plus := (side.reset seed (ok.before before)).1
  have after := agesForward seed ok.cap ok.clear prev before
  have reset : (col e.j c i.val b).marchWait.val = 65 := by
    rw [(marchData act prev.on st.on).2,marchRegular (i:=atCol e.j c i.val q) prev.on
      (.inl (earlyClock seed (ok.clear i q before prev).1 (before.trans ok.cap) prev.on))]
    have next : Seventeen.resumed (cells (atCol e.j c i.val q)) (col e.j c i.val q).marchWait =
        Seventeen.halfway := ite_eq_left ⟨pos,low,failed⟩
    exact congrArg Fin.val next
  refine ⟨j,side,?_⟩
  have more := Finset.card_le_card (ok.bigger seed before)
  unfold effort
  simp only [show p₁ = 132 by rfl,show linkPrice = 66 by rfl]
  rcases lag with h|h <;> omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
