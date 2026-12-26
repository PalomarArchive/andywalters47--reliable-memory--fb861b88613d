module

public import Gacs.Paper.Gap15.Broken

/-! G, §§14.19, 15.12 and 15.16. Prove that a fast departure has an earlier announcement or a retirement. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {x : ℤ} {a t r : Time} {v w : S} {k : ℕ} {d : DieTable A}

/-- Implementation conditions on the already declared timers.
A shared timer is not required. A surviving step may serve,
pause, reload or cancel each clock, or leave it unannounced. -/
structure Timed (d : DieTable A) : Prop where
  length : ∀ j, 4 ≤ d.duration j
  action : ∀ u z, permittedWrite A u z → (A.F u).kind.live → (A.F z).kind.live →
    (A.F z).dying.self = true → ∀ j,
    served (meter A.F (d.clock j) u) (status A.F (d.clock j) z) ∨
      d.clock j z = loaded (d.duration j)

def credit (d : DieTable A) (k : ℕ) (v : S) :=
  (A.F v).kind.live ∧ ∀ j, k < Fourteen.remaining A.F (d.clock j) v

namespace Timed
variable (h : Timed d)

include h in
/-- Any unannounced live letter has enough time left for
four calls, whatever the hidden state of the timers. -/
theorem fresh (l : (A.F v).kind.live) (off : (A.F v).dying.self = false) :
    credit d 4 v :=
  ⟨l,fun j => (h.length j).trans_lt (unannounced _ _ (by have := h.length j; omega) l off)⟩

include h in
/-- Each permitted clock update consumes at most one call
from a lower bound of at most four, away from retirement. -/
theorem spend (l : credit d (k+1) v) (bound : k < 4) (live : ¬terminal (A.F v))
    (e : permittedWrite A v w) : credit d k w := by
  have b := d.stays e l.1 live (fun j => by have := l.2 j; omega)
  refine ⟨b,fun j => ?_⟩
  by_cases flag : (A.F w).dying.self = true
  · have pos : 0 < d.duration j := by have := h.length j; omega
    rcases h.action _ _ e l.1 b flag j with a|a
    · have g := Fourteen.charged pos a
      have z := l.2 j
      rw [Fourteen.remaining,status,ite_eq_left l.1] at z
      change k+1 < Fourteen.left (meter A.F (d.clock j) v) at z
      unfold Fourteen.remaining
      omega
    rw [Fourteen.remaining,status,ite_eq_left b]
    change k < Fourteen.left (meter A.F (d.clock j) w)
    simpa [Fourteen.left,meter,flag,a,loaded,pos.ne'] using (bound.trans_le (h.length j))
  exact bound.trans ((h.fresh b (Bool.eq_false_iff.mpr flag)).2 j)

include h in
/-- For two lower periods every live member that starts with
more than k+2 calls keeps more than k, except at a retirement.
The first actual switch may occur immediately after the start. -/
theorem pair (g : Ground A) (q : t ≤ a+2*A.M.P.lower)
    (tests : checkedSwitches A x a t)
    (cut : ∀ u ∈ Set.Icc a t, ¬terminal (A.F (A.h x u)))
    (bound : k ≤ 2) (start : credit d (k+2) (A.h x a)) (less : a < t) :
    ∀ u ∈ Set.Icc a t, credit d k (A.h x u) := by
  have first (y : S) (e : permittedWrite A (A.h x a) y) :=
    h.spend start (show k+1 < 4 by omega) (cut _ ⟨le_rfl,less.le⟩) e
  refine shortHold g q tests (credit d k) (fun _ z => (g.letters _ z.1).1)
    ⟨start.1,fun j => by have := start.2 j; omega⟩ ?_ ?_
  · intro y e
    exact ⟨(first y e).1,fun j => by have := (first y e).2 j; omega⟩
  · intro b l _ e y f
    exact h.spend (first _ e) (by omega) (cut _ ⟨l.1.le,l.2⟩) f

end Timed

end
end Gacs.Paper.Gap15
