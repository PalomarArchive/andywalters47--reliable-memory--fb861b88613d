module

public import Gacs.Paper.Gap15.Kin
public import Gacs.Paper.Gap15.Opening

/-! G → 15.16. Recover the passive reset for each crossed site from the actual 15.15 departure. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {x : ℤ} {b : Time} {n i : ℕ} {o : ℤ} {w : Dormant A p₁}

/-- At the actual end of a living visit, the new latent
letter has a full passive clock. This follows from one ordinary
local assignment even if the previous state had arbitrary credit. -/
theorem Dormant.restart (w : Dormant A p₁) (a : Ground A)
    (m : switch A.h x b) (t : Fourteen.guard A.M A.h x b true)
    (old : ∃ u, u < b ∧ ∀ v ∈ Set.Ioo u b, (A.F (A.h x v)).kind.live)
    (latent : (A.F (A.h x b)).kind = .latent) : w.wait (A.h x b) = loaded p₁ := by
  obtain ⟨u,l,e⟩ := old
  obtain ⟨v,s₀,q,_⟩ := prior a.regular.finite (zero_le.trans_lt l) m
  obtain ⟨y,k,k'⟩ := exists_between (max_lt l q.1)
  have live := e y ⟨(le_max_left _ _).trans_lt k,k'⟩
  rw [throughout a.regular.right q ((le_max_right _ _).trans k.le) k'] at live
  have h := prior_legal (M := A.M) a.regular.right q
    (permitted a.tests a.regular.right a.regular.finite s₀ q (a.letters _ live).1 (arm_self _ t))
  exact (w.update _ _ h latent).resolve_right (fun c => live.2 c.1)

namespace Boundary
variable {b : Boundary p n}

/-- The two tests for a retreating cell are that it actually
was alive just before departure and the switch is tested.
No constraint is placed on the resulting passive counter. -/
def Departures (b : Boundary p n) :=
  ∀ i < n, b.x i < b.x (i+1) →
    (∃ u, u < b.time (i+1) ∧ ∀ v ∈ Set.Ioo u (b.time (i+1)), (A.F (A.h (b.site i) v)).kind.live) ∧
    Fourteen.guard A.M A.h (b.site i) (b.time (i+1)) true

/-- The last crossing of any swept interior site is a
departure of a living cell with the tested assignment. -/
theorem departure (z : b.Departures) (l : b.site 0 ≤ x) (r : x < b.site n)
    (g : b.site (b.finalIndex x) = x) :
    (∃ u, u < b.crossedAt x ∧ ∀ v ∈ Set.Ioo u (b.crossedAt x),
      (A.F (A.h x v)).kind.live) ∧ Fourteen.guard A.M A.h x (b.crossedAt x) true := by
  obtain ⟨q,_,e⟩ := b.finalVisit l r
  have h : b.x (b.finalIndex x) < b.x (b.finalIndex x+1) := by
    by_contra! k
    have y : b.site (b.finalIndex x+1) ≤ b.site (b.finalIndex x) :=
      add_le_add_right (mul_le_mul_of_nonneg_right k (by positivity)) _
    exact Nat.not_succ_le_self _ (e _ q (y.trans g.le))
  have y := z _ q h
  rw [g] at y
  exact y

/-- A swept site observed during the final visit of the
current prefix is a valid starting point for the passive
invisibility argument. Earlier crossings do not matter. -/
theorem vacated (v : b.Survey o) (h : b.Departures) (m : mesh s (b.strip o) x)
    {u : Time} (f : b.time n ≤ u) (g : u ≤ b.time (n+1)) (w : Dormant A p₁) :
    Vacated w x (b.crossedAt x) u := by
  obtain ⟨l,r⟩ := b.within v.positive m
  obtain ⟨e,a,d,q,_⟩ := b.death v.deaths l r m.2
  obtain ⟨old,guard⟩ := departure h l r e
  exact ⟨v.ground,q,d.trans f,fun _ t => v.tests x m _ ⟨a.trans_lt t.1,t.2.trans g⟩,
    w.restart v.ground q guard old⟩

end Boundary

end
end Gacs.Paper.Gap15
