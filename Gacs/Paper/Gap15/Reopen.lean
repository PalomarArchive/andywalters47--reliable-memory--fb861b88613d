module

public import Gacs.Paper.Gap15.Settlement

/-! G, §§15.12 and 15.16. Localize the return of an unmarked donor after a real loss of support. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {x : ℤ} {a b₀ t : Time}

def surfaceAt (p : Fields A) (x : ℤ) (t : Time) :=
  anyExposed (p.input (Fields.nearby (A := A) x t))

/-- A continuously occupied member interval with the actual
§10 checks on its updates. No assumption about neighboring
healing counts, exposure, or whether a reset occurs. -/
structure Resident (p : Fields A) (x : ℤ) (a b : Time) : Prop where
  ground : Ground A
  ctl : p.controls
  start : switch A.h x a
  live : ∀ u ∈ Set.Icc a b, (atCell A ⟨x,u⟩).kind = .member
  check : ∀ u ∈ Set.Ioc a b, switch A.h x u → Fourteen.guard A.M A.h x u true

/-- The last unexposed call before a clean grant. The switch
between these two observations left a zero count and no mark.
The first observation need not have had positive count. -/
structure Reopen (p : Fields A) (x : ℤ) (i z r : Time) : Prop where
  before : i < z
  after : z ≤ r
  upper : z < i+A.M.P.upper
  recent : r < z+A.M.P.upper
  fired : switch A.h x z
  old : holdsUntil A x i z
  same : ∀ u ∈ Set.Icc z r, A.h x u = A.h x z
  action : producedAt A x i z
  notOpen : ¬surfaceAt p x i
  low : ¬Fourteen.higher (p.input (Fields.nearby (A := A) x i))
  ready : (p.repair (A.h x z)).decaying = false
  empty : loadAt p ⟨x,z⟩ = 0
  now : slowMark (p.input (Fields.nearby (A := A) x r)) (p.delay (A.h x r))

namespace Resident
variable (c : Resident p x a b₀)

include c in
/-- A previous input is obtained directly from consecutive
switches in the member interval. The output obeys 14.22. -/
theorem step {u z : Time} (l : a ≤ u) (f : switch A.h x u)
    (j : Seven.nextSwitch A.h x u z) (k : z ≤ b₀) :
    ∃ i, u < i ∧ i < z ∧ z < i+A.M.P.upper ∧ holdsUntil A x i z ∧
      producedAt A x i z ∧ A.h x i = A.h x u ∧
      repairControl (p.input (Fields.nearby (A := A) x i)) (p.delay (A.h x i)) =
        ((p.repair (A.h x z)).healing,(p.repair (A.h x z)).decaying,p.delay (A.h x z)) := by
  have o := c.ground.regular.right
  have e : (A.F (A.h x u)).kind.live := by
    have y : (A.F (A.h x u)).kind = .member := c.live u ⟨l,j.1.le.trans k⟩
    rw [y]; trivial
  have d : a < z := l.trans_lt j.1
  obtain ⟨i,r,s₀,m,b₁,w⟩ := observation c.ground.tests o c.ground.regular.finite
    f j (c.ground.letters _ e).1 (c.check _ ⟨d,k⟩ j.2.1)
  have g := (lt_add_of_pos_right i (div_pos A.M.P.pos (by norm_num : (0:Time) < 4))).trans_le s₀
  refine ⟨i,r,g,m,?_,w,b₁,c.ctl _ _ w ?_ ?_⟩
  · intro t h
    exact (throughout o j (r.le.trans h.1) h.2).trans b₁.symm
  · change (p.repair (A.h x i)).toActor.kind.live
    rw [p.actor,b₁]; exact e
  · rw [p.actor]
    have h : (A.F (A.h x z)).kind = .member := c.live z ⟨d.le,k⟩
    rw [h]; trivial
end Resident

/-- The two observations surrounding a clearance fit in
strictly less than two upper dwells, even with unequal phases. -/
theorem Reopen.close {i z r : Time} (e : Reopen p x i z r) :
    r < i+2*A.M.P.upper := by
  rw [two_mul,←add_assoc]
  exact e.recent.trans (add_lt_add_left e.upper _)

end
end Gacs.Paper.Gap15
