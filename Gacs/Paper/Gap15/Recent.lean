module

public import Gacs.Paper.Gap15.RealStay
public import Gacs.Paper.S14.Recent

/-! G → 15.12. Recover boundary read times with the physical clock and no supplied switch list. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {a b c d t : Time} {p : Fields A} {x : ℤ}

namespace Fields.Open
variable (g : p.Open x a b)
include g

/-- All the local exposure evidence restricts to a shorter interval. -/
theorem trim (l : a ≤ c) (r : d ≤ b) : p.Open x c d := by
  have f := Set.Icc_subset_Icc l r
  exact ⟨g.regular,g.finite,g.high,g.test,g.law,fun u h => g.bright u (f h),
    fun u h => g.guard u (f h),fun u h => g.memberAt u (f h),fun u h => g.edge u ⟨l.trans_lt h.1,h.2.trans_le r⟩⟩

/-- After one full upper dwell inside a live exposed interval
there is a last switch inside the interval. It carries the exact
letter at the requested date. -/
theorem recent (l : a+s.high ≤ t) (r : t ≤ b) :
    ∃ z, a ≤ z ∧ z ≤ t ∧ t ≤ z+s.high ∧ switch A.h x z ∧
      A.h x t = A.h x z ∧ ∀ u, u ≤ t → switch A.h x u → u ≤ z := by
  have w (u : Time) (h : u ≤ t) (e : t ≤ u+A.M.P.upper) : u ∈ Set.Icc a b := by
    rw [g.high] at e
    exact ⟨le_of_add_le_add_right (l.trans e),h.trans r⟩
  have up' : up A.M A.h x t := fun u h e => (g.bright u (w u h e)).1
  have ob' : observed A.M A.h x t := fun u h e => g.guard u (w u h e.le)
  obtain ⟨u,k,q,m⟩ := last_switch g.test up' ob' (g.high.le.trans (le_add_self.trans l))
  obtain ⟨z,f,e,h,v⟩ := latest g.regular g.finite x t
  have i := v u k m
  refine ⟨z,(w u k q.le).1.trans i,f,?_,e,h,v⟩
  rw [g.high] at q
  exact q.le.trans (add_le_add_left i _)

end Fields.Open

end
end Gacs.Paper.Gap15
