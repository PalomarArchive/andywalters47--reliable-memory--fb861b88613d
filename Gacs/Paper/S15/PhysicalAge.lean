module

public import Gacs.Paper.S15.Reset

/-! C13.10, 13.3, 14.23 and 19.12.
Use the actual input seen on a clean
step. Test a negative clock correction
against the stored depths in this row. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

def onView (v : Ten.Input (Actor s)) (z : Cell s) :=
  z.age = v.center.age ∨
  (∃ w, z.age = (march (basis v) w).1.age) ∨
  z.age = (healSync (basis v) v.center.depth).age ∨
  (v.center.age.val = s.U-1 ∧ z.age.val = 0)

def negativeRead (v : Ten.Input (Actor s)) (z : Cell s) :=
  reverseCut v.center.age z.age ∧
  ∃ j, syncRequest (basis v) v.center.depth j ∧ toNeighbor (basis v) j < 0 ∧
    z.age = (healSync (basis v) v.center.depth).age

/-- The previous age-change estimates
apply to a literal write on the current
input view, including the depth read. -/
theorem view_writes {v : Ten.Input (Actor s)} {z : Cell s} (h : onView v z) :
    writesAge v.center.toCell z := by
  rcases h with e|⟨w,e⟩|e|e
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨basis v,w,rfl,e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨basis v,v.center.depth,rfl,e⟩))
  exact Or.inr (Or.inr (Or.inr e))

/-- A step increasing age in ordinary
order by more than one needs a negative
request at the actual observed neighbor,
while crossing backwards through zero. -/
theorem negative_or_unit {v : Ten.Input (Actor s)} {z : Cell s} (h : onView v z) :
    z.age.val ≤ v.center.age.val+1 ∨ negativeRead v z := by
  rcases ordinary_upper (writer_amount (view_writes h)) with k|⟨a,b⟩
  · exact Or.inl k
  have c := long_age s
  right
  refine ⟨⟨a,b⟩,?_⟩
  rcases h with e|⟨w,e⟩|e|e
  · rw [e] at b; omega
  · rw [e] at b
    have m := march_amount (basis v) w
    change (basis v).center.age.val = 0 at a
    omega
  · have r : ∃ j, syncRequest (basis v) v.center.depth j := by
      by_contra! n
      rw [e] at b
      simp only [healSync,syncAge,ite_eq_right (n false),ite_eq_right (n true)] at b
      change (basis v).center.age.val = 0 at a
      omega
    obtain ⟨j,r⟩ := r
    have k := (cut_offset b a).2
    change offset (basis v).center.age _ = _ at k
    rw [e,selected_sync _ _ _ r,adjusted] at k
    exact ⟨j,r,Int.sign_eq_neg_one_iff_neg.mp k,e⟩
  omega

variable {S D : Type} (A : Scene s S D)

def printedAge :=
  ∀ (w : Config ℤ S) x z,
    Ten.produced A.M.L A.M.Tr (Ten.neighborhood A.M.L A.M.B w x) z →
    (A.F (w x)).kind.live → (A.F z).kind.live →
    onView (view A.M.L A.F A.M.B w x) (A.F z).toCell

/-- The marked grid supplies the
actual age writer at a live site in a
clean neighborhood under this local
test of the transition table. -/
theorem read_age (d : Grid A) (r : printedAge A) {x : ℤ} {n : ℕ}
    (t : soundRow A x n) (p : intact A x (n+1))
    (l : liveAt A x n) (m : liveAt A x (n+1)) :
    onView (scan A x n) (atCell A (tick x (n+1))) :=
  r (atTime A.h n) x _ (d.correct x n p t) l m

end
end Gacs.Paper.Fifteen
