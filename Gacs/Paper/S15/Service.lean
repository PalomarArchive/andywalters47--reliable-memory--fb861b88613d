module

public import Gacs.Paper.S15.Decay

/-! pp.150–151, p.157. Price a single
period of persistent exposure, keeping
observations and timer outputs separate
from the other repair and death rules. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

structure DecayRead (s : Level) where
  u : Input (Repair s)
  delay : Counter p₂
  death : Timer p₂

variable {s : Level} (i j : DecayRead s)
def due := remainingCalls i.u.center.decaying i.delay i.death
def marked := (control i.u i.delay).2
def output := (decay i.u i.death).2

def counted :=
  anyExposed i.u ∧ output i = some j.death ∧
    marked i = (j.u.center.decaying,j.delay)

/-- The charge at a read is positive
and no more than three times p₂ plus a
single tick even with arbitrary timer data. -/
theorem due_range : 1 ≤ due i ∧ due i ≤ 3*p₂+1 := by
  have h := Fourteen.range i.death (by decide)
  have e := i.delay.isLt
  unfold due remainingCalls waitMore
  split_ifs <;> omega

/-- On each continued exposure, an
actual surviving update with its measured
Delays consumes exactly one invocation. -/
theorem one_exposure (h : counted i j) : due i = due j + 1 := by
  have v := decay_decrease i.u i.delay i.death j.death h.1 h.2.1
  rw [show (control i.u i.delay).2 = _ from h.2.2] at v
  exact v

variable (x : ℕ → DecayRead s) {n : ℕ}

/-- A surviving run allows arbitrary
changes in the other fields, including
changes to both neighboring records. -/
theorem survive_count (e : ∀ m < n, counted (x m) (x (m+1))) :
    due (x 0) = n + due (x n) ∧ n < due (x 0) := by
  induction n with
  | zero => exact ⟨by simp,(due_range _).1⟩
  | succ n ih =>
    have k := (ih (fun m h => e m (by omega))).1
    have d := one_exposure _ _ (e n (by omega))
    have p := (due_range (x (n+1))).1
    omega

/-- At the next exposed read the kill
occurs if and only if this is the last
required action. -/
theorem expiry (e : ∀ m < n, counted (x m) (x (m+1)))
    (a : anyExposed (x n).u) :
    output (x n) = none ↔ n+1 = due (x 0) := by
  have k := (survive_count x e).1
  rw [output,decay_last _ (x n).delay _ a]
  unfold due at k ⊢
  omega

/-- Freshly exposed and unmarked costs
exactly 3p₂. Already marked with a fresh
death timer costs exactly 2p₂. -/
theorem fresh_exposure (h : i.delay = loaded p₂) (k : i.death = fresh p₂) :
    due i = if i.u.center.decaying then 2*p₂ else 3*p₂ := by
  rw [due,h,k]
  cases i.u.center.decaying <;> decide

end
end Gacs.Paper.Fifteen
