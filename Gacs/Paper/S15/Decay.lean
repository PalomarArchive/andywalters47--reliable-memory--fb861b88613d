module

public import Gacs.Paper.S15.Late

/-! Algorithm 15.1 and 14.22. Both
read the current row, including the old
Decaying bit. The p₂ guard and the two
p₂ phases in Die are separate counters. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level}

def decay (u : Input (Repair s)) (y : Timer p₂) :=
  if decayCall u then dieAction u.center.toCell y
  else (u.center.toCell,some (fresh p₂))

def waitMore (w : Counter p₂) := if w.val = 0 then p₂+1 else w.val

def remainingCalls (f : Bool) (w : Counter p₂) (y : Timer p₂) :=
  if f then Fourteen.left y else waitMore w + 2*p₂

/-- An already decaying exposed cell
calls Die even when no new delay fires.
It retains the flag in Control-decay and
the ordinary two-phase cost applies. -/
theorem active_decay (u : Input (Repair s)) (w : Counter p₂) (y : Timer p₂)
    (e : anyExposed u) (f : u.center.decaying = true) :
    (control u w).2.1 = true ∧ decay u y = dieAction u.center.toCell y ∧
    (decay u y).2 = next y := by
  refine ⟨(slow_decay u w e).2.1.mpr (Or.inl f),?_,?_⟩
  · exact ite_eq_left (show decayCall u from ⟨f,e⟩)
  rw [decay,ite_eq_left (show decayCall u from ⟨f,e⟩),dieAction]
  cases next y <;> rfl

/-- A cell that was not decaying cannot
call Die on the same tick as raising the flag. -/
theorem first_flag (u : Input (Repair s)) (w : Counter p₂) (y : Timer p₂)
    (e : anyExposed u) (f : u.center.decaying = false) :
    ((control u w).2.1 = true ↔ w.val = 1) ∧
    decay u y = (u.center.toCell,some (fresh p₂)) := by
  have k : ¬decayCall u := fun h => Bool.false_ne_true (f.symm.trans h.1)
  exact ⟨by rw [(slow_decay u w e).2.1,f]; simp,ite_eq_right k⟩

/-- For an exposed cell, whether it is
already decaying or is still waiting for
the flag, the service requirement drops
by one on each surviving invocation. -/
theorem decay_decrease (u : Input (Repair s)) (w : Counter p₂) (y z : Timer p₂)
    (e : anyExposed u) (d : (decay u y).2 = some z) :
    remainingCalls u.center.decaying w y =
      remainingCalls (control u w).2.1 (control u w).2.2 z + 1 := by
  cases f : u.center.decaying
  · obtain ⟨a,h⟩ := first_flag u w y e f
    rw [h] at d
    have k := Option.some.inj d
    change fresh p₂ = z at k
    subst z
    simp only [remainingCalls,(slow_decay u w e).2.2,a]
    have t := w.isLt
    norm_num [waitMore,waitStep,Fourteen.left,fresh,loaded,p₂,p₀,healSpan,delta] at t ⊢
    split_ifs <;> simp_all <;> try omega
    have k : w.val ≠ 0 := fun b => (show w ≠ 0 from by assumption) (Fin.ext b)
    omega
  obtain ⟨h,_,g⟩ := active_decay u w y e f
  rw [g] at d
  simp only [remainingCalls,h,ite_true]
  exact drops _ (by decide) d

/-- The last exposed call is exactly
the one with a single action outstanding. -/
theorem decay_last (u : Input (Repair s)) (w : Counter p₂) (y : Timer p₂)
    (e : anyExposed u) :
    (decay u y).2 = none ↔ remainingCalls u.center.decaying w y = 1 := by
  cases f : u.center.decaying
  · rw [(first_flag u w y e f).2]
    simp only [remainingCalls,Bool.false_eq_true,ite_false]
    norm_num [p₂,p₀,delta,healSpan]
  rw [(active_decay u w y e f).2.2]
  exact (last y (by decide)).1

end
end Gacs.Paper.Fifteen
