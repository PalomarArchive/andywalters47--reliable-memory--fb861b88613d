module

public import Gacs.Paper.Gap15.Interior
public import Gacs.Paper.Gap15.Margin

/-! G → 15.17. Apply the competing clocks, last crossings, legitimate growth and physical ancestry on one boundary. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {p : Fields A} {n : ℕ} {o : ℤ}

namespace Boundary
variable (b : Boundary p n)

def endTime := b.time (n+1)
def edge (o : ℤ) := rightPoint (b.strip o) b.endTime
def baseHere (o : ℤ) := baseAt A (b.edge o)

/-- Hypotheses at the first time, going back, that the path
reaches either side of the search rectangle. The path need not
have any prescribed number of reversals. -/
structure Exit (b : Boundary p n) (o : ℤ) : Prop where
  test : b.surveyed o
  limit : b.endTime ≤ b.time 0+splitDuration s
  endPoint : (radius:ℤ) ≤ b.shift n ∨ b.time 0+splitDuration s ≤ b.endTime
  inner : innerAddr s (addrAt A (b.edge o))
  start : b.baseHere o ≤ b.site 0

/-- The charged form of 15.16 for an internal sweep. Either
there is an opening with explicit space and age bounds, or some
offending point has a physical ancestry to an incoming boundary
animation. This is a disjunction, not an exclusion of the latter. -/
theorem opening (f : Table A) (h : b.Exit o) (r : Refill A (b.time 0) b.endTime o) :
    Opening A (b.strip o) b.endTime splitYears ∨
      ∃ x, mesh s (b.strip o) x ∧ b.exception o (b.baseHere o) 0 ⟨x,b.endTime⟩ := by
  have q := h.test n le_rfl
  obtain ⟨t,w⟩ := b.size (b.wide le_rfl h.endPoint r)
  have g : b.baseHere o ≤ (b.strip o).l :=
    h.start.trans (le_add_of_nonneg_right (mul_nonneg q.positive (by positivity)))
  obtain ⟨col,inter⟩ := inside_origin (A := A) (G := b.strip o) (t := b.endTime) h.inner g
  have d := within_split h.limit
  by_cases e : ∃ x, mesh s (b.strip o) x ∧ b.exception o (b.baseHere o) 0 ⟨x,b.endTime⟩
  · exact Or.inr e
  refine Or.inl ⟨by rw [q.width]; exact t,by rw [q.width]; exact w,inter,?_⟩
  intro x i j l
  have m : mesh s (b.strip o) x := ⟨i,fits_aligned A j⟩
  have a := (b.dichotomy f h.test col (Nat.zero_le _) (f.budget.safeAge (Nat.le_add_right _ _)) d m j l).resolve_right
    (fun k => e ⟨x,m,k⟩)
  exact ⟨a.1,by simpa only [Nat.zero_add,endTime] using a.bound d⟩

end Boundary

end
end Gacs.Paper.Gap15
