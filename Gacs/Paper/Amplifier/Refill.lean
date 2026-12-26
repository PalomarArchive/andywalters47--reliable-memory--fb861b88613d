module

public import Gacs.Paper.Amplifier.Occupancy

/-! Consumer E, Lemma 21.3. Receive the
surviving attacker and the two outcomes
of the local creation races. In oriented
coordinates the attacker is to the left.
The calculation covers both directions,
including hits at the deadline. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} (u : Image b) (w : Sample b) (n : ℕ) (x : ℤ)

def offset (j : Bool) (x y : ℤ) := if j then y-x else x-y

def visit (j : Bool) (d t : Time) (y : ℤ) :=
  ∃ r z h, d ≤ r ∧ r ≤ t ∧ offset j x z = y ∧ see u n w z r = some h

def race (B y : ℤ) (seen : ℤ → Prop) :=
  (seen (y+B) ∧ (y+B ≤ -B → seen (y+2*B) ∨
    ∃ z, y+2*B < z ∧ z < y+3*B ∧ seen z)) ∨
  (∃ z, y+B < z ∧ z < y+2*B ∧ seen z ∧ seen (z+B))

/-- With a surviving nonadjacent attacker
within range, a successful creation or an
interfering creation in these races puts
a body across the requested tile. -/
theorem crossing {B y : ℤ} {seen : ℤ → Prop}
    (g : -3*B < y) (k : y ≤ -B) (r : race B y seen) :
    ∃ z, |z| < B ∧ seen z := by
  rcases r with ⟨h,l⟩ | ⟨z,p,q,s,t⟩
  · by_cases a : y+B ≤ -B
    · rcases l a with v | ⟨z,p,q,s⟩
      · exact ⟨y+2*B,by rw [abs_lt]; omega,v⟩
      · exact ⟨z,by rw [abs_lt]; omega,s⟩
    exact ⟨y+B,by rw [abs_lt]; omega,h⟩
  by_cases a : z ≤ -B
  · exact ⟨z+B,by rw [abs_lt]; omega,t⟩
  exact ⟨z,by rw [abs_lt]; omega,s⟩

def refills (d t : Time) :=
  ∃ (j : Bool) (y : ℤ), -3*(B b.plan.R n:ℤ) < y ∧ y ≤ -(B b.plan.R n:ℤ) ∧
    (∀ r, d ≤ r → r ≤ t → r ≤ d+look b.plan n →
      ∃ z h, offset j x z = y ∧ see u n w z r = some h) ∧
    (d+look b.plan n ≤ t → race (B b.plan.R n) y (visit u w n x j d (d+look b.plan n)))

/-- Signed coordinates preserve the
integer distance to the tile. -/
theorem offset_abs (j : Bool) (x z : ℤ) : |offset j x z| = |z-x| := by
  cases j
  · exact abs_sub_comm _ _
  · rfl

/-- The races rule out a trailing gap of
one full contact window. If a gap remains,
the attacker itself supplies the current
witness within two body lengths. -/
theorem refill_control {d t : Time} (k : trailing u w n x d t)
    (p₀ : 0 < d) (r : refills u w n x d t) : control u w n x t := by
  obtain ⟨j,y,p,q,s,a⟩ := r
  have l : t < d+look b.plan n := by
    by_contra! m
    obtain ⟨z,v,r₀,x₀,h,u₀,l₀,i,e⟩ := crossing p q (a m)
    apply k.2.2 r₀ u₀ (l₀.trans m)
    refine ⟨x₀,h,?_,e⟩
    unfold across
    rwa [← offset_abs j,i]
  obtain ⟨y₀,h,i,e⟩ := s t k.1 le_rfl l.le
  refine ⟨⟨y₀,h,?_,e⟩,?_⟩
  · rw [← offset_abs j,i,abs_lt]
    omega
  have m : t-look b.plan n < d := by
    by_cases z : look b.plan n ≤ t
    · exact (tsub_lt_iff_left z).mpr (by rwa [add_comm])
    rw [tsub_eq_zero_of_le (le_of_not_ge z)]
    exact p₀
  obtain ⟨r₁,v₁,v₂,v₃⟩ := k.2.1 _ m
  refine ⟨r₁,⟨v₂.le.trans k.1,?_⟩,v₃⟩
  change t < r₁+look b.plan n
  exact lt_of_le_of_lt le_tsub_add (add_lt_add_left v₁ _)

end
end Gacs.Paper.SelfOrg
