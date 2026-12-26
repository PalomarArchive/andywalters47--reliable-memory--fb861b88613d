module

public import Gacs.Paper.S14.Possible
public import Gacs.Paper.S14.View

/-! Hypotheses for applying 10.16 around an actual
switch while verifying Lemmas 14.6 and 14.18. Only
the equations on pp.103–105 are used. See #4091. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Alphabet Input Rob Period clear failure wide)

variable {S D : Type} (M : Rob S D)

def passed (h : History ℤ S) :=
  ∀ x a i, (∀ j, i ≠ .rand j) → clear M.L M.B M.P.upper h x a (wide i) →
    ¬failure M.L M.Tr M.B M.P h x a i

variable {h : History ℤ S} {x y : ℤ} {v : Time} {j : Bool}

def guard (h : History ℤ S) (x : ℤ) (v : Time) (j : Bool) :=
  ∀ a, a ≤ v → v ≤ a+2*M.P.upper → clear M.L M.B M.P.upper h x a j

/-- A sufficient union of test rectangles extends
four upper periods back and three forward. Specific
anchors may use smaller support. -/
theorem cover (u : ∀ t : Time, v < t+4*M.P.upper → t ≤ v+3*M.P.upper →
      ¬Ten.affects M.L M.B h x t j) :
    guard M h x v j := by
  intro a l r t d
  apply u
  · have p := r.trans_lt (add_lt_add_left d.1 (2*M.P.upper))
    rwa [show t+4*M.P.upper = t+2*M.P.upper+2*M.P.upper by ring]
  · exact d.2.trans (add_le_add_left l _)

/-- The direct checks of a donor up to two body
widths away are covered at the same time anchors by
the full neighborhood check at the child. -/
theorem direct_guard (g : guard M h x v true) (d : |y-x| ≤ 2*(M.B:ℤ)) :
    guard M h y v false := by
  rintro a l r t b ⟨z,k,o⟩
  exact g a l r t b ⟨z,direct_in d k,o⟩

/-- Direct checks at the central site in particular
are covered by those via its neighbors. -/
theorem own_guard (g : guard M h x v true) : guard M h x v false :=
  direct_guard _ g (by simp)

/-- The §16.4 progress test for this body is available even
when the wide computation test is centered on its donor. -/
def armGuard (h : History ℤ S) (y : ℤ) (v : Time) :=
  ∃ x, |y-x| ≤ (M.B:ℤ) ∧ guard M h x v true

theorem arm_self (g : guard M h x v true) : armGuard M h x v :=
  ⟨x,by simp,g⟩

theorem arm_direct (g : armGuard M h y v) : guard M h y v false := by
  rcases g with ⟨x,b,e⟩
  exact direct_guard M e (b.trans (by omega))

end
end Gacs.Paper.Fourteen
