module

public import Gacs.Paper.S15.Prefix

/-! Pp.156 and 158, part 4 on the first
grid. The running bound is on the
absolute date v₀, even after the initial
or later clean interval has started. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {g : Time → OpenGap} {a k f n L : ℕ} {x y : ℤ}

def rowAges (g : Time → OpenGap) (a k n : ℕ) :=
  ∀ x, ageClaim A a k g (tick x n)

def youngAt (k f n : ℕ) (x : ℤ) :=
  (atCell A (tick x n)).kind = .germ ∧ (ageAt A (tick x n)).val < k+2*(n-f)+1

/-- At integer dates the stronger
right-age assertion is exactly its
cross-multiplied natural-number version. -/
theorem tick_age (d : Grid A) :
    rightAgeAt A a k (tick x n) ↔
      2*a+(ageAt A (tick x n)).val ≤ 2*n+k+1 := by
  simp only [rightAgeAt,d.period,Ten.one,tick,ageAt,mul_one]
  rw [← add_assoc]
  exact_mod_cast Iff.rfl

/-- The newborn germ of p.134 always
satisfies this upper bound on later rows. -/
theorem starting_age (d : Grid A) (t : a ≤ n) (h : seed A (tick x n)) :
    (atCell A (tick x n)).kind = .germ ∧ rightAgeAt A a k (tick x n) := by
  obtain ⟨_,_,_,e⟩ := h
  have m : (atCell A (tick x n)).age.val = 0 := by rw [e]; rfl
  exact ⟨by rw [e]; rfl,(tick_age A d).mpr (by unfold ageAt; omega)⟩

/-- Any one ordinary increase, or
an age-preserving parental transfer,
fits into the budget from a strictly
earlier row. -/
theorem pass_age (d : Grid A) (h : rightAgeAt A a k (tick y n))
    (z : (ageAt A (tick x (n+1))).val ≤ (ageAt A (tick y n)).val+1) :
    rightAgeAt A a k (tick x (n+1)) := by
  rw [tick_age A d] at h ⊢
  omega

/-- The death clause selecting a new
edge starts its age comparison at f₀,
which need not equal v₀. An interior
site passed over by that comparison
satisfies the absolute bound. -/
theorem passed_age (d : Grid A) (t : a ≤ f) (u : f ≤ n) (h : youngAt A k f n x) :
    (atCell A (tick x n)).kind = .germ ∧ rightAgeAt A a k (tick x n) := by
  exact ⟨h.1,(tick_age A d).mpr (by have := h.2; omega)⟩

end
end Gacs.Paper.Fifteen
