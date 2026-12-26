module

public import Gacs.Paper.Gap15.Short
public import Gacs.Paper.S17.Parent

/-! G → 15.16. Eliminate the fast death alternative using the actual two-stage Die instruction, with a separate cut exception. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {v w : S}

def terminal (x : Actor s) :=
  cut s x.age.val ∧ (x.doomed = true ∨ (x.kind = .germ ∧ ¬innerAddr s x.addr.val))

/-- Each immediate kill needs a finishing Die invocation, except
at the printed removal by Finish. If the announcement has just
gone up, every armed timer must have either obeyed 14.2, or been
reloaded. Reuse and sharing of timers are permitted. There may be
different delays for different invocations. -/
structure DieTable (A : Scene s S D) where
  duration : ℕ → ℕ
  length : ∀ i, 2 ≤ duration i
  clock : ∀ i, S → Counter (duration i)
  kill : ∀ v w, permittedWrite A v w → (A.F v).kind.live → ¬(A.F w).kind.live →
    terminal (A.F v) ∨ ∃ i, next (meter A.F (clock i) v) = none
  reset : ∀ v w, permittedWrite A v w → (A.F v).kind.live → (A.F w).kind.live →
    (A.F v).dying.self = false → (A.F w).dying.self = true →
    ∀ i, served (meter A.F (clock i) v) (status A.F (clock i) w) ∨
      (clock i w) = loaded (duration i)
  stable : ∀ v w, permittedWrite A v w → (A.F v).kind = .member → (A.F w).kind.live →
    cut s (A.F v).age.val → (A.F w).doomed = true → (A.F v).doomed = true

namespace DieTable
variable (d : DieTable A)

/-- Every visible delay is positive with at least two calls
in its second phase. -/
theorem loadedSafe (v : S) (l : (A.F v).kind.live) (k : (A.F v).dying.self = false)
    (i : ℕ) : 2 < Fourteen.remaining A.F (d.clock i) v :=
  (d.length i).trans_lt (unannounced _ _ (by have := d.length i; omega) l k)

/-- Before a retirement the local removal instruction cannot
fire if every timer is above its last call. -/
theorem stays (e : permittedWrite A v w) (l : (A.F v).kind.live) (t : ¬terminal (A.F v))
    (k : ∀ i, 1 < Fourteen.remaining A.F (d.clock i) v) : (A.F w).kind.live := by
  by_contra y
  obtain ⟨i,a⟩ := (d.kill _ _ e l y).resolve_left t
  have h := (last _ (by have := d.length i; omega)).1.mp a
  have z := k i
  rw [Fourteen.remaining,status,ite_eq_left l] at z
  exact z.ne' h

/-- Starting unannounced leaves every timer with more than
one call after the first surviving write. -/
theorem paid (e : permittedWrite A v w) (l : (A.F v).kind.live)
    (a : (A.F v).dying.self = false) (b : (A.F w).kind.live) (i : ℕ) :
    1 < Fourteen.remaining A.F (d.clock i) w := by
  have h := d.length i
  by_cases z : (A.F w).dying.self = false
  · exact (d.loadedSafe w b z i).trans' (by decide)
  rcases d.reset v w e l b a (by simpa using z) i with y|y
  · have v₀ := d.loadedSafe v l a i
    rw [Fourteen.remaining,status,ite_eq_left l] at v₀
    change 2 < left (meter A.F (d.clock i) v) at v₀
    have w₀ := charged (by omega) y
    unfold Fourteen.remaining
    omega
  rw [Fourteen.remaining,status,ite_eq_left b]
  change 1 < left (meter A.F (d.clock i) w)
  simp only [left,meter,y,loaded,show d.duration i ≠ 0 by omega,ite_false]
  split <;> omega

end DieTable

end
end Gacs.Paper.Gap15
