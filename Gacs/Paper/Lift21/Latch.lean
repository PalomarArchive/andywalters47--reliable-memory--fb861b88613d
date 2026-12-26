module

public import Gacs.Paper.S20.March
public import Gacs.Paper.S14.Record

/-! D → 21.11. Reserve the start-age choice of §14.13 two switches in advance under the actual pending March convention. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

open Twelve Thirteen Fourteen Twenty

variable {s : Level}

/-- Algorithm 14.13 at the p.136 once-per-stage choice. Use the
fourth read of the start age, before the March guard can stall.
At every other address the propagation rule is unchanged. -/
def stageBit (u : Ten.Input (Sprout s)) (w : Counter p₁) (rand : Bool) :=
  if takeCoin u.center ∧ w.val ≠ p₁-3 then u.center.dominant
  else passDominant u rand

/-- A center at the beginning of a nonempty stage. -/
def poised (x : Sprout s) (w : Counter p₁) (k : ℕ) :=
  takeCoin x ∧ x.age.val < x.stageEnd.val ∧ w.val = k

/-- The fields used here are the local writes on a surviving center.
No sibling test or timing of the other side is assumed. -/
structure CenterTick (u : Ten.Input (Sprout s)) (w : Counter p₁)
    (rand : Bool) (y : Sprout s) (v : Counter p₁) : Prop where
  kind : y.kind = u.center.kind
  addr : y.addr = u.center.addr
  age : y.age = (pendingMarch (basis (onActors u)) w).1.age
  timer : v = (pendingMarch (basis (onActors u)) w).2
  start : y.stageStart = (stageUpdate u.center.toCell).stageStart
  finish : y.stageEnd = (stageUpdate u.center.toCell).stageEnd
  bit : y.dominant = stageBit u w rand

/-- Before the guard is due, a blocked or unblocked read does
exactly the same thing to both age and countdown. -/
theorem count_before_due {u : Ten.Input (Cell s)} {w : Counter p₁} (d : 1 < w.val) :
    (pendingMarch u w).1 = u.center ∧ (pendingMarch u w).2.val = w.val-1 := by
  have z : w.val ≠ 0 := by omega
  simp [pendingMarch,march,waitStep,z,ne_of_gt d]

variable {u : Ten.Input (Sprout s)} {w : Counter p₁} {rand : Bool}
    {y : Sprout s} {v : Counter p₁}

/-- Each of the two reserved steps stays in the same starting
age and stage, irrespective of the guard consulted by March. -/
theorem CenterTick.still (e : CenterTick u w rand y v)
    {k : ℕ} (l : 1 < k) (p : poised u.center w k) : poised y v (k-1) := by
  obtain ⟨⟨g,c,d⟩,a,b⟩ := p
  have h := count_before_due (u := basis (onActors u)) (w := w) (by omega)
  have r : y.age = u.center.age := by rw [e.age,h.1]; rfl
  have t : stageUpdate u.center.toCell = u.center.toCell :=
    ite_eq_right fun q => a.ne q.2
  refine ⟨⟨e.kind.trans g,by rw [e.addr,c],?_⟩,?_,?_⟩
  · rw [r,d,e.start,t]
  · rw [r,e.finish,t]
    exact a
  · rw [e.timer,h.2,b]

/-- The charged input determines the retained bit. In particular
the second time, not the anchor's input, is being paid for. -/
theorem CenterTick.capture (e : CenterTick u w rand y v)
    (p : poised u.center w (p₁-3)) : y.dominant = rand := by
  rw [e.bit]
  simp [stageBit,passDominant,p.1,p.2.2]

/-- Announce the request at countdown p₁−1. On every continuation
with three surviving updates, the center retains the input sampled
after the next two switches. -/
theorem two_ahead {u₁ u₂ : Ten.Input (Sprout s)} {w₁ w₂ : Counter p₁}
    {b₀ b₁ : Bool}
    (p : poised u.center w (p₁-1))
    (a : CenterTick u w b₀ u₁.center w₁)
    (b : CenterTick u₁ w₁ b₁ u₂.center w₂)
    (c : CenterTick u₂ w₂ rand y v) : y.dominant = rand :=
  c.capture (b.still (by decide : 1 < p₁-2) (a.still (by decide) p))

/-- Once a center is past the charged read, a repeated call at
the same age preserves the bit, including any blocked due tick. -/
theorem CenterTick.retains (e : CenterTick u w rand y v)
    (c : u.center.addr.val = center s)
    (h : w.val < p₁-3 ∨ u.center.age ≠ u.center.stageStart) :
    y.dominant = u.center.dominant := by
  rw [e.bit]
  rcases h with r|r
  · by_cases j : takeCoin u.center
    · simp [stageBit,j,ne_of_lt r]
    · simp [stageBit,j,passDominant,c]
  · simp [stageBit,takeCoin,r,passDominant,c]

end
end Gacs.Paper.Lift21
