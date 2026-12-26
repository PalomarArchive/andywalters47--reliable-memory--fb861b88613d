module

public import Gacs.Paper.S15.Unit

/-! Spacing of point bodies in the unaligned
model of 15.3. A cell that just died may still
contribute its old occupied position. At zero
we use the initial row. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {x : ℤ} {t v : Time}

def priorSite (i : ℤ) (b : Time) :=
  (b = 0 ∧ A.M.L.present (A.h i b)) ∨
    ∃ a, leftValue A.h i b a ∧ A.M.L.present a

/-- Two nonintersecting old bodies are spaced
by the same B as bodies in every ordinary row.
In the positive-time case use a single common
earlier observation of the two left limits. -/
theorem apart_prior (r : Regular A.M.L.vacancy A.M.B A.h) {y : ℤ}
    (a : priorSite A x v) (b : priorSite A y v) (l : x < y) : x+A.M.B ≤ y := by
  rcases a with ⟨e,h⟩|⟨i,⟨u,d,p⟩,h⟩ <;>
    rcases b with ⟨f,k⟩|⟨j,⟨w,g,q⟩,k⟩
  · exact r.legal v x y h k l
  · exact False.elim (g.not_ge (e.le.trans zero_le))
  · exact False.elim (d.not_ge (f.le.trans zero_le))
  obtain ⟨b,m,n⟩ := exists_between (max_lt d g)
  have hi := p b ((le_max_left _ _).trans_lt m) n
  have hj := q b ((le_max_right _ _).trans_lt m) n
  exact r.legal b x y (by simpa only [Ten.Alphabet.present,atTime,hi] using h) (by simpa only [Ten.Alphabet.present,atTime,hj] using k) l

def oldSites (r : Regular A.M.L.vacancy A.M.B A.h) : Spacing A.M.B :=
  ⟨priorSite A,fun a b l => apart_prior A r a b l⟩

/-- A positive date has an old value even if
nothing is changing at that time. This uses finite
switches on bounded intervals. -/
theorem prior_at (r : rightConstant A.h) (f : finiteSwitches A.h) (p : 0 < v) :
    ∃ z, leftValue A.h x v z := by
  obtain ⟨u,l,d,e,h⟩ := latest r f x v
  rcases lt_or_eq_of_le l with k|k
  · refine ⟨A.h x u,u,k,fun t a b => ?_⟩
    by_contra j
    obtain ⟨w,g,m,n⟩ := change_between r a.le j
    exact g.not_ge (h _ (m.trans b.le) n)
  subst u
  rcases d with d|⟨s,g,_⟩
  · exact False.elim (p.ne d.symm)
  exact ⟨_,g⟩

/-- A vacant-to-occupied transition after one
upper period admits a test anchor for date zero of
Condition 10.16, ending no more than two upper
periods before the update. -/
theorem birth_anchor (d : A.M.P.upper < v) (b : Ten.birth A.M.L A.h x v) :
    ∃ a, a ≤ v ∧ v ≤ a+2*A.M.P.upper ∧ Ten.date0 A.M.L A.M.P A.h x a v := by
  obtain ⟨now,z,⟨u,l,g⟩,old⟩ := b
  have p := A.M.P.pos.trans_le A.M.P.ordered
  have k : v-A.M.P.upper < v := tsub_lt_self (p.trans d) p
  obtain ⟨w,o,r⟩ := exists_between (max_lt (max_lt l d) k)
  obtain ⟨j,m⟩ := max_lt_iff.mp o
  obtain ⟨i,n⟩ := max_lt_iff.mp j
  have f : w-A.M.P.upper+A.M.P.upper = w := tsub_add_cancel_of_le n.le
  refine ⟨w-A.M.P.upper,(tsub_le_self.trans r.le),?_,?_⟩
  · rw [two_mul,← add_assoc,f]
    exact tsub_le_iff_right.mp m.le
  rw [Ten.date0,f]
  refine ⟨by rw [g _ i r]; exact old,⟨r,Or.inr ⟨z,⟨u,l,g⟩,?_⟩,?_⟩,?_⟩
  case refine_3 =>
    rw [two_mul,← add_assoc,f]
    exact tsub_le_iff_right.mp m.le
  · intro eq
    exact old (eq ▸ now)
  intro y j e
  by_contra! t
  rcases e with e|⟨a,h,k⟩
  · exact j.not_ge (e.le.trans zero_le)
  have c := left_unique h (show leftValue A.h x y z from
    ⟨u,i.trans j,fun a d b => g a d (b.trans t)⟩)
  exact k ((g _ (i.trans j) t).trans c.symm)

end
end Gacs.Paper.Fifteen
